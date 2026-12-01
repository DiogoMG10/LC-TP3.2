# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")


with app.setup:
    import marimo as mo
    import z3 as z


@app.cell
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 2

    ## Raiz quadrada inteira

    Pretende-se verificar formalmente um programa que calcula
    a raiz quadrada inteira de um número natural $n$,
    utilizando apenas somas.

    O programa original é:

    ```python
    INPUT n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    As variáveis são inteiros sem sinal de $w$ bits,
    sendo $w$ par. Considera-se erro a ocorrência de
    overflow na soma `s + t`.

    Pretende-se analisar:

    - A correção parcial do programa;
    - A segurança relativamente ao overflow;
    - A terminação do programa.

    A abordagem segue os Capítulos 3, 4 e 6 dos materiais
    da disciplina, utilizando o Z3 como solver.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## 1. Representação do CFA

    ### 1.1. Formulação matemática

    Consideramos o vetor de variáveis:

    $$
    X=(n,r,s,t)
    $$

    e o respetivo clone $X'=(n',r',s',t')$.

    O maior inteiro sem sinal representável com $w$ bits é:

    $$
    M=2^w-1
    $$

    Definimos o domínio original das variáveis por:

    $$
    D_w(X)\equiv
    \bigwedge_{v\in X}(0\leq v\leq M)
    $$

    A pré-condição e a pós-condição do programa são:

    $$
    A(X)\equiv 0\leq n\leq M\land n<B
    $$

    $$
    \Phi(X)\equiv r^2\leq n<(r+1)^2
    $$

    O CFA possui cinco locais:

    - `system`: inicialização;
    - `loop`: avaliação da condição do ciclo;
    - `body`: execução do corpo do ciclo;
    - `stop`: terminação normal;
    - `error`: ocorrência de overflow.

    As ações dos locais são definidas através das seguintes
    transformações:

    $$
    F_{\mathrm{system}}(X)=(n,0,1,1)
    $$

    $$
    F_{\mathrm{body}}(X)=(n,r+1,s+t+2,t+2)
    $$

    Nos restantes locais, a transformação é a identidade.

    A expressão $s+t+2$ resulta da ordem das atribuições:
    a atualização de $s$ utiliza o valor de $t$ já atualizado.

    A partir da transformação de cada local $\ell$,
    definimos a relação de transição:

    $$
    T_\ell(X,X')\equiv X'=F_\ell(X)
    $$

    e o transformador weakest pre-condition:

    $$
    \mathsf{wp}_\ell(Q)(X)=Q(F_\ell(X))
    $$

    Ambos são derivados das mesmas atribuições simbólicas.

    As guardas dos ramos são avaliadas sobre os dados
    produzidos pelo local de origem. Assim, um ramo
    $\ell\rightarrow\ell'$ é representado por:

    $$
    T_\ell(X,X')\land
    \mathsf{sw}_{\ell,\ell'}(X')
    $$

    Os locais `stop` e `error` são terminais e não
    possuem ramos de saída. A pós-condição é verificada
    separadamente no local `stop`.

    **Precisão aritmética.**

    No modelo BitVec utilizamos $w+2$ bits, mantendo
    $M=2^w-1$ como limite efetivo do programa.

    Para operandos pertencentes ao domínio original:

    $$
    r+1\leq 2^w
    $$

    $$
    t+2\leq 2^w+1
    $$

    $$
    s+t+2\leq 2^{w+1}
    $$

    Estes resultados são representáveis com $w+2$ bits.

    A precisão adicional permite observar o resultado
    exato da soma antes de decidir se ocorre overflow.

    A guarda de `body` para `error` verifica $s'>M$,
    enquanto a guarda para `loop` verifica $s'\leq M$.

    Na pós-condição, os operandos são estendidos para
    $2w+5$ bits antes das somas e multiplicações,
    evitando truncatura no cálculo dos quadrados.

    No modelo Int utilizamos aritmética inteira exata,
    representando explicitamente os mesmos limites.
    """)
    return


@app.cell
def _():

    # Contribuição LLM:
    # construção do CFA parametrizado, relações de transição,
    # guardas e transformadores weakest pre-condition.

    def criar_cfa(w, B, tipo="BitVec"):

        if type(w) is not int or w < 2 or w % 2 != 0:
            raise ValueError(
                "w deve ser um inteiro positivo e par."
            )

        if type(B) is not int or not 1 <= B <= 2**w:
            raise ValueError(
                "B deve pertencer ao intervalo [1, 2**w]."
            )

        if tipo not in ("BitVec", "Int"):
            raise ValueError(
                "O tipo deve ser BitVec ou Int."
            )

        M = 2**w - 1

        # Teoria de base e operações
        if tipo == "BitVec":

            largura = w + 2
            sort = z.BitVecSort(largura)

            def constante(v):
                return z.BitVecVal(v, largura)

            le = z.ULE
            lt = z.ULT

        else:

            sort = z.IntSort()

            def constante(v):
                return z.IntVal(v)

            def le(a, b):
                return a <= b

            def lt(a, b):
                return a < b

        # Variáveis e respetivos clones
        X = tuple(
            z.Const(nome, sort)
            for nome in ("n", "r", "s", "t")
        )

        X_next = tuple(
            z.Const(nome, sort)
            for nome in (
                "n_next", "r_next", "s_next", "t_next"
            )
        )

        n, r, s, t = X

        locais = (
            "system", "loop", "body", "stop", "error"
        )

        # Ações dos locais
        atribuicoes = {
            "system": (
                n,
                constante(0),
                constante(1),
                constante(1)
            ),

            "loop": X,

            "body": (
                n,
                r + 1,
                s + t + 2,
                t + 2
            ),

            "stop": X,

            "error": X
        }

        # Relações de transição derivadas das ações
        transicoes = {
            local: z.And(*[
                x_next == expressao
                for x_next, expressao
                in zip(
                    X_next,
                    atribuicoes[local]
                )
            ])
            for local in locais
        }

        # Pré-condição
        precondicao = z.And(
            le(constante(0), n),
            le(n, constante(M)),
            lt(n, constante(B))
        )

        # Domínio original das variáveis
        dominio_original = z.And(*[
            z.And(
                le(constante(0), v),
                le(v, constante(M))
            )
            for v in X
        ])

        # Estado admissível à entrada de system.
        # r, s e t são arbitrários dentro do domínio original.
        estado_inicial = z.And(
            precondicao,
            dominio_original
        )

        # Guardas avaliadas sobre o estado de saída
        guardas = {
            ("system", "loop"): precondicao,

            ("loop", "body"): le(s, n),

            ("loop", "stop"): lt(n, s),

            ("body", "loop"): le(s, constante(M)),

            ("body", "error"): lt(constante(M), s)
        }

        # Pós-condição sem truncatura
        if tipo == "BitVec":

            # Precisão final: 2w + 5 bits
            n_ext = z.ZeroExt(largura + 1, n)
            r_ext = z.ZeroExt(largura + 1, r)

            postcondicao = z.And(
                z.ULE(r_ext * r_ext, n_ext),
                z.ULT(
                    n_ext,
                    (r_ext + 1) * (r_ext + 1)
                )
            )

        else:

            postcondicao = z.And(
                r >= 0,
                r * r <= n,
                n < (r + 1) * (r + 1)
            )

        # Weakest pre-condition por substituição simultânea
        def wp(local, Q):

            substituicoes = tuple(
                zip(X, atribuicoes[local])
            )

            return z.substitute(Q, *substituicoes)

        return {
            "w": w,
            "B": B,
            "M": M,
            "tipo": tipo,
            "sort": sort,

            "X": X,
            "X_next": X_next,

            "locais": locais,
            "inicial": "system",
            "terminais": ("stop", "error"),

            "atribuicoes": atribuicoes,
            "transicoes": transicoes,
            "guardas": guardas,

            "precondicao": precondicao,
            "postcondicao": postcondicao,

            "dominio_original": dominio_original,
            "estado_inicial": estado_inicial,

            "constante": constante,
            "le": le,
            "lt": lt,

            "wp": wp
        }

    return (criar_cfa,)


@app.cell
def _():
    mo.md(r"""
    ### 1.2. Locais e ramos do CFA

    A tabela seguinte é gerada diretamente a partir da
    estrutura de dados do CFA.

    Para efeitos de apresentação, consideramos $w=4$,
    $B=16$ e a teoria BitVec. Esta configuração admite
    todas as entradas representáveis, incluindo entradas
    que podem provocar overflow.

    A coluna Ação representa a transformação local.
    A guarda é avaliada após essa transformação.
    """)
    return


@app.cell
def _(criar_cfa):

    # Contribuição LLM:
    # apresentação do CFA a partir da estrutura implementada.

    def tabela_cfa(cfa):

        linhas = []

        for origem in cfa["locais"]:

            ramos = [
                (destino, guarda)
                for (local, destino), guarda
                in cfa["guardas"].items()
                if local == origem
            ]

            acao = "; ".join(
                f"{variavel}' = {expressao}"
                for variavel, expressao
                in zip(
                    cfa["X"],
                    cfa["atribuicoes"][origem]
                )
            )

            if not ramos:

                linhas.append({
                    "Local": origem,
                    "Ação": acao,
                    "Destino": "Terminal",
                    "Guarda": "—"
                })

            else:

                for destino, guarda in ramos:

                    linhas.append({
                        "Local": origem,
                        "Ação": acao,
                        "Destino": destino,
                        "Guarda": str(z.simplify(guarda))
                    })

        return linhas

    cfa_exemplo = criar_cfa(
        w=4,
        B=16,
        tipo="BitVec"
    )

    mo.ui.table(
        tabela_cfa(cfa_exemplo),
        selection=None
    )

    return


@app.cell
def _():
    mo.md(r"""
    ### 1.3. Invariante e preservação da precisão original

    A utilização de $w+2$ bits não deve alterar o
    comportamento do programa original.

    Para demonstrar essa propriedade, consideramos o
    seguinte candidato a invariante à entrada de `loop`:

    $$
    I(X)\equiv
    D_w(X)\land n<B
    \land t=2r+1
    \land s=(r+1)^2
    \land r^2\leq n
    $$

    #### Inicialização

    Depois da ação de `system`:

    $$
    r=0,\quad s=1,\quad t=1
    $$

    Verificam-se as relações:

    $$
    t=2r+1,\qquad s=(r+1)^2,\qquad r^2=0\leq n
    $$

    A guarda de `system` garante que a entrada é admissível.
    Portanto, o invariante é estabelecido inicialmente.

    #### Preservação

    Admitindo que $I(X)$ se verifica e que $s\leq n$,
    a execução do corpo produz:

    $$
    r'=r+1
    $$

    $$
    t'=t+2=2r'+1
    $$

    $$
    s'=s+t+2=(r+2)^2=(r'+1)^2
    $$

    Além disso:

    $$
    (r')^2=s\leq n
    $$

    Como $w$ é par e $(r+1)^2\leq n\leq M$:

    $$
    r'\leq 2^{w/2}-1\leq M
    $$

    Consequentemente:

    $$
    t'=2r'+1
    \leq 2^{w/2+1}-1
    \leq M
    $$

    A última desigualdade é válida para $w\geq 2$.

    Assim, as atualizações de $r$ e $t$ permanecem dentro
    da precisão original, mesmo quando ocorre overflow
    na atualização de $s$.

    Se $s'\leq M$, o CFA regressa a `loop` e preserva
    o invariante.

    Se $s'>M$, o CFA termina em `error`, conservando
    o resultado excessivo para permitir observar o overflow.

    Como `loop` não altera os dados, o domínio original
    também é preservado nas transferências para `body`
    e `stop`.

    O estado inicial pertence ao domínio original.
    Os valores de $r$, $s$ e $t$ são inicialmente
    arbitrários nesse domínio, sendo substituídos
    pela ação de `system`.

    O invariante não é acrescentado às relações de
    transição. A sua validade será verificada através
    das obrigações de inicialização e preservação,
    evitando assumir aquilo que se pretende demonstrar.
    """)
    return


@app.cell
def _():

    # Contribuição LLM:
    # representação do candidato a invariante e
    # operações auxiliares sobre predicados.

    def invariante_ciclo(cfa):

        n, r, s, t = cfa["X"]

        # Precisão suficiente para representar os quadrados.
        if cfa["tipo"] == "BitVec":

            extensao = r.size() + 1

            n_i = z.ZeroExt(extensao, n)
            r_i = z.ZeroExt(extensao, r)
            s_i = z.ZeroExt(extensao, s)
            t_i = z.ZeroExt(extensao, t)

            le_i = z.ULE

        else:

            n_i, r_i, s_i, t_i = n, r, s, t

            def le_i(a, b):
                return a <= b

        return z.And(
            cfa["dominio_original"],
            cfa["precondicao"],

            t_i == 2 * r_i + 1,

            s_i == (r_i + 1) * (r_i + 1),

            le_i(r_i * r_i, n_i)
        )

    def predicado_next(cfa, predicado):

        return z.substitute(
            predicado,
            *tuple(zip(
                cfa["X"],
                cfa["X_next"]
            ))
        )

    def estado_concreto(variaveis, valores):

        if len(variaveis) != len(valores):
            raise ValueError(
                "Número de variáveis e valores diferente."
            )

        return z.And(*[
            variavel == valor
            for variavel, valor
            in zip(variaveis, valores)
        ])

    return (
        estado_concreto,
        invariante_ciclo,
        predicado_next
    )


@app.cell
def _():
    mo.md(r"""
    ### 1.4. Validação do CFA

    Para verificar a validade de uma implicação
    $P\Rightarrow Q$, submetemos ao solver a fórmula:

    $$
    P\land\neg Q
    $$

    Se o resultado for `unsat`, a implicação é válida.

    O resultado `sat` indica a existência de um
    contraexemplo e `unknown` representa uma
    verificação inconclusiva.

    Os testes incluem:

    - Inicialização e preservação do invariante;
    - Transições concretas normais e de overflow;
    - Guardas complementares e restrições da entrada;
    - Coerência entre as ações, as relações de
      transição e os transformadores wp;
    - Ausência de truncatura na precisão auxiliar;
    - Preservação dos limites originais de r e t;
    - Representação correta da asserção final.

    As verificações são realizadas em BitVec e Int.

    Os testes com resultado esperado `sat` asseguram
    a existência das transições concretas, evitando
    que a sua validação seja satisfeita trivialmente
    por uma relação de transição impossível.

    A validação desta alínea não pretende ainda
    demonstrar a segurança global para um determinado
    limite B, nem resolver os sistemas de CHCs.
    """)
    return


@app.cell
def _():

    # Contribuição LLM:
    # função comum para executar e registar consultas SMT.

    def verificar_smt(
        nome,
        formula,
        esperado,
        timeout=5000
    ):

        solver = z.Solver()
        solver.set(timeout=timeout)
        solver.add(formula)

        resultado = solver.check()

        detalhe = ""

        if resultado == z.sat and esperado == z.unsat:

            detalhe = str(solver.model())

        elif resultado == z.unknown:

            detalhe = solver.reason_unknown()

        if resultado == esperado:

            estado = "OK"

        elif resultado == z.unknown:

            estado = "Inconclusivo"

        else:

            estado = "FALHOU"

        return {
            "Teste": nome,
            "Esperado": str(esperado),
            "Obtido": str(resultado),
            "Estado": estado,
            "Detalhe": detalhe
        }

    return (verificar_smt,)


@app.cell
def _(
    criar_cfa,
    estado_concreto,
    predicado_next,
    verificar_smt
):

    # Contribuição LLM:
    # testes essenciais da semântica e estrutura do CFA.

    def testar_cfa(tipo, timeout=5000):

        cfa = criar_cfa(4, 16, tipo)

        X = cfa["X"]
        X_next = cfa["X_next"]

        n, r, s, t = X

        T = cfa["transicoes"]
        sw = cfa["guardas"]
        wp = cfa["wp"]

        resultados = []

        # 1. Transições concretas
        #
        # Cada caso verifica a existência da transição e
        # a impossibilidade de uma saída diferente.

        casos = [
            (
                "Inicialização",
                "system",
                (8, 3, 7, 9),
                (8, 0, 1, 1),
                "loop"
            ),
            (
                "Entrada no ciclo",
                "loop",
                (8, 1, 4, 3),
                (8, 1, 4, 3),
                "body"
            ),
            (
                "Iteração normal",
                "body",
                (8, 1, 4, 3),
                (8, 2, 9, 5),
                "loop"
            ),
            (
                "Saída do ciclo",
                "loop",
                (8, 2, 9, 5),
                (8, 2, 9, 5),
                "stop"
            ),
            (
                "Overflow com t atualizado",
                "body",
                (9, 2, 9, 5),
                (9, 3, 16, 7),
                "error"
            )
        ]

        for nome, origem, entrada, saida, destino in casos:

            contexto = z.And(
                estado_concreto(X, entrada),
                T[origem]
            )

            saida_esperada = z.And(
                estado_concreto(X_next, saida),
                predicado_next(
                    cfa,
                    sw[(origem, destino)]
                )
            )

            resultados.append(
                verificar_smt(
                    f"{nome}: existência",
                    z.And(
                        contexto,
                        saida_esperada
                    ),
                    z.sat,
                    timeout
                )
            )

            resultados.append(
                verificar_smt(
                    f"{nome}: resultado e guarda",
                    z.And(
                        contexto,
                        z.Not(saida_esperada)
                    ),
                    z.unsat,
                    timeout
                )
            )

        # 2. Complementaridade das guardas
        for origem, destino1, destino2 in (
            ("loop", "body", "stop"),
            ("body", "loop", "error")
        ):

            resultados.append(
                verificar_smt(
                    f"Guardas complementares: {origem}",
                    z.Not(z.Xor(
                        sw[(origem, destino1)],
                        sw[(origem, destino2)]
                    )),
                    z.unsat,
                    timeout
                )
            )

        # 3. Restrição exclusiva n < B
        cfa_restrito = criar_cfa(4, 9, tipo)
        n_restrito = cfa_restrito["X"][0]

        resultados.append(
            verificar_smt(
                "Exclusão de n = B",
                z.And(
                    n_restrito == 9,
                    cfa_restrito["precondicao"]
                ),
                z.unsat,
                timeout
            )
        )

        # 4. Domínio de entrada e limite superior
        resultados.append(
            verificar_smt(
                "Exclusão de n > M",
                z.And(
                    n == 16,
                    cfa["precondicao"]
                ),
                z.unsat,
                timeout
            )
        )

        resultados.append(
            verificar_smt(
                "Admissão de n = M quando B = 2**w",
                z.And(
                    n == cfa["M"],
                    cfa["precondicao"]
                ),
                z.sat,
                timeout
            )
        )

        # 5. Coerência do wp para um predicado arbitrário
        Q = z.Function(
            "Q_teste_" + tipo,
            *([cfa["sort"]] * len(X)),
            z.BoolSort()
        )

        Q_atual = Q(*X)
        Q_seguinte = Q(*X_next)

        for local in cfa["locais"]:

            resultados.append(
                verificar_smt(
                    f"Coerência wp: {local}",
                    z.And(
                        T[local],
                        z.Xor(
                            wp(local, Q_atual),
                            Q_seguinte
                        )
                    ),
                    z.unsat,
                    timeout
                )
            )

        # 6. Asserção final sem truncatura.
        #
        # Com w = 4, o quadrado 16 não cabe em 4 bits.
        # A raiz inteira de 15 é, matematicamente, 3.
        # Estes são testes da expressão da pós-condição,
        # não afirmações sobre a acessibilidade dos estados.

        resultados.append(
            verificar_smt(
                "Pós-condição válida: n=15, r=3",
                z.And(
                    n == 15,
                    r == 3,
                    z.Not(cfa["postcondicao"])
                ),
                z.unsat,
                timeout
            )
        )

        resultados.append(
            verificar_smt(
                "Pós-condição inválida: n=15, r=2",
                z.And(
                    n == 15,
                    r == 2,
                    cfa["postcondicao"]
                ),
                z.unsat,
                timeout
            )
        )

        return [
            {
                "Tipo": tipo,
                "w": 4,
                **resultado
            }
            for resultado in resultados
        ]

    return (testar_cfa,)


@app.cell
def _(
    criar_cfa,
    invariante_ciclo,
    predicado_next,
    verificar_smt
):

    # Contribuição LLM:
    # verificação SMT das obrigações indutivas e
    # da fidelidade à precisão original.

    def testar_invariante(w, tipo, timeout=10000):

        # Todas as entradas representáveis são admissíveis.
        cfa = criar_cfa(w, 2**w, tipo)

        n, r, s, t = cfa["X"]
        _, r_next, s_next, t_next = cfa["X_next"]

        T = cfa["transicoes"]
        sw = cfa["guardas"]

        le = cfa["le"]
        constante = cfa["constante"]
        M = cfa["M"]

        I = invariante_ciclo(cfa)
        I_next = predicado_next(cfa, I)

        resultados = []

        # 1. Inicialização do invariante
        resultados.append(
            verificar_smt(
                "Inicialização do invariante",
                z.And(
                    cfa["estado_inicial"],
                    T["system"],
                    predicado_next(
                        cfa,
                        sw[("system", "loop")]
                    ),
                    z.Not(I_next)
                ),
                z.unsat,
                timeout
            )
        )

        # 2. Preservação nos ramos de loop.
        #
        # Como a ação de loop é a identidade,
        # o invariante deve manter-se em body e stop.

        for destino in ("body", "stop"):

            resultados.append(
                verificar_smt(
                    f"Preservação em loop -> {destino}",
                    z.And(
                        I,
                        T["loop"],
                        predicado_next(
                            cfa,
                            sw[("loop", destino)]
                        ),
                        z.Not(I_next)
                    ),
                    z.unsat,
                    timeout
                )
            )

        # Contexto de execução do corpo
        contexto_body = z.And(
            I,
            sw[("loop", "body")],
            T["body"]
        )

        # 3. Preservação numa iteração sem overflow
        resultados.append(
            verificar_smt(
                "Preservação após iteração normal",
                z.And(
                    contexto_body,
                    predicado_next(
                        cfa,
                        sw[("body", "loop")]
                    ),
                    z.Not(I_next)
                ),
                z.unsat,
                timeout
            )
        )

        # 4. Limites de r e t, mesmo quando s sofre overflow
        limites_rt = z.And(
            le(constante(0), r_next),
            le(r_next, constante(M)),
            le(constante(0), t_next),
            le(t_next, constante(M))
        )

        resultados.append(
            verificar_smt(
                "Preservação dos limites de r e t",
                z.And(
                    contexto_body,
                    z.Not(limites_rt)
                ),
                z.unsat,
                timeout
            )
        )

        # 5. Ausência de truncatura na precisão auxiliar.
        #
        # Verificação independente do invariante:
        # utiliza apenas o domínio original dos operandos.

        if tipo == "BitVec":

            r_ext = z.ZeroExt(2, r)
            s_ext = z.ZeroExt(2, s)
            t_ext = z.ZeroExt(2, t)

            somas_exatas = z.And(
                z.ZeroExt(2, r_next) == r_ext + 1,

                z.ZeroExt(2, t_next) == t_ext + 2,

                z.ZeroExt(2, s_next) == s_ext + t_ext + 2
            )

            resultados.append(
                verificar_smt(
                    "Ausência de truncatura auxiliar",
                    z.And(
                        cfa["dominio_original"],
                        T["body"],
                        z.Not(somas_exatas)
                    ),
                    z.unsat,
                    timeout
                )
            )

        return [
            {
                "Tipo": tipo,
                "w": w,
                **resultado
            }
            for resultado in resultados
        ]

    return (testar_invariante,)


@app.cell
def _(testar_cfa, testar_invariante):

    # Contribuição LLM:
    # execução e apresentação dos resultados reais
    # das verificações da primeira alínea.

    resultados_alinea1 = [
        resultado
        for tipo_teste in ("BitVec", "Int")
        for resultado in testar_cfa(tipo_teste)
    ] + [
        resultado
        for tipo_teste in ("BitVec", "Int")
        for w_teste in (2, 4, 6)
        for resultado in testar_invariante(
            w_teste,
            tipo_teste
        )
    ]

    resumo_alinea1 = {
        estado: sum(
            resultado["Estado"] == estado
            for resultado in resultados_alinea1
        )
        for estado in (
            "OK",
            "FALHOU",
            "Inconclusivo"
        )
    }

    mo.vstack([
        mo.md(r"""
        #### Resultados obtidos

        A tabela apresenta os resultados efetivamente
        devolvidos pelo solver.
        """),

        mo.ui.table(
            resultados_alinea1,
            selection=None
        ),

        mo.md(
            f"""
            **Resumo da validação**

            - Total: {len(resultados_alinea1)}
            - Bem-sucedidas: {resumo_alinea1["OK"]}
            - Falhadas: {resumo_alinea1["FALHOU"]}
            - Inconclusivas: {resumo_alinea1["Inconclusivo"]}
            """
        )
    ])

    return


@app.cell
def _():
    mo.md(r"""
    ### 1.5. Validações a realizar nas restantes alíneas

    O CFA será reutilizado nas verificações seguintes,
    conforme os requisitos do enunciado.

    Mantêm-se obrigatórias:

    - A execução direta do programa para todas as
      entradas representáveis com w pequeno;
    - A comparação dos resultados sem overflow
      com `math.isqrt(n)`;
    - A confirmação do menor valor de n que provoca
      overflow relativamente a `B_max(w)`;
    - A validação de cada CHC através do modelo
      devolvido pelo Spacer;
    - A validação do traço concreto de erro,
      verificando todas as guardas e transições;
    - A prova de terminação.

    Estas validações serão implementadas nas
    alíneas correspondentes.

    ### Contribuição da LLM

    A ferramenta LLM colaborou na formulação matemática,
    implementação do CFA, representação do overflow,
    construção dos transformadores wp e elaboração
    das verificações SMT.

    As decisões de modelação foram discutidas com
    os elementos do grupo antes da implementação.

    As componentes de código elaboradas com a
    colaboração da LLM estão identificadas por comentários.

    A ligação para o diálogo será incluída no
    relatório final.
    """)
    return


if __name__ == "__main__":
    app.run()
