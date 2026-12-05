# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

# TP3 — Exercício 2
# Versão 0.4.2 — Correção do validador de certificados

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")


with app.setup:
    import marimo as mo
    import z3 as z
    import platform
    from time import perf_counter
    from statistics import median
    from importlib.metadata import version
    from math import isqrt


@app.cell
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 2

    ## Raiz quadrada inteira

    Considere-se o programa:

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

    As variáveis são inteiros sem sinal de $w$ bits, com
    $w$ positivo e par. Considera-se erro o overflow
    na soma `s + t`.

    Pretende-se representar o programa através de um CFA,
    verificar a segurança e a correção parcial utilizando
    CHCs, determinar o maior limite exclusivo de entrada
    seguro e demonstrar a terminação.

    Seguimos os Capítulos 3, 4 e 6 dos materiais da disciplina.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## 1. Representação do CFA

    ### 1.1. Formulação

    O vetor de estado e o seu clone são:

    $$
    X=(n,r,s,t),\qquad X'=(n',r',s',t')
    $$

    Seja $M=2^w-1$ o maior inteiro sem sinal representável.

    Definimos o domínio original, a pré-condição e a pós-condição:

    $$
    D_w(X)\equiv\bigwedge_{v\in X}0\leq v\leq M
    $$

    $$
    A(X)\equiv 0\leq n\leq M\land n<B
    $$

    $$
    \Phi(X)\equiv r^2\leq n<(r+1)^2
    $$

    O estado inicial satisfaz $Init(X)=A(X)\land D_w(X)$.
    Os valores iniciais de $r,s,t$ são arbitrários dentro
    do domínio original e são substituídos pela inicialização.

    O CFA possui cinco locais: `system`, `loop`, `body`,
    `stop` e `error`.

    As ações não triviais são:

    $$
    F_{\mathrm{system}}(X)=(n,0,1,1)
    $$

    $$
    F_{\mathrm{body}}(X)=(n,r+1,s+t+2,t+2)
    $$

    Nos restantes locais, a ação é a identidade.
    A expressão $s+t+2$ utiliza o valor atualizado de $t$.

    A relação de transição e o weakest pre-condition
    são derivados das mesmas atribuições:

    $$
    T_\ell(X,X')\equiv X'=F_\ell(X)
    $$

    $$
    wp_\ell(Q)(X)=Q(F_\ell(X))
    $$

    As guardas são avaliadas após a ação de origem:

    $$
    T_a(X,X')\land sw_{a,b}(X')
    $$

    Os locais `stop` e `error` são terminais.
    A asserção final é verificada em `stop`, separadamente
    da ocorrência de overflow.

    #### Precisão aritmética

    Utilizamos BitVecs de $w+2$ bits para representar
    exatamente os resultados das somas antes do teste
    de overflow. Para operandos do domínio original:

    $$
    r+1\leq 2^w,\qquad t+2\leq 2^w+1
    $$

    $$
    s+t+2\leq 2^{w+1}<2^{w+2}-1
    $$

    O limite efetivo permanece $M$.
    Todas as comparações BitVec são sem sinal.

    A pós-condição utiliza uma extensão para $2w+5$
    bits antes das somas e multiplicações, evitando
    truncatura no cálculo dos quadrados.

    Em Int, a aritmética é exata e os limites da
    precisão original são representados explicitamente.
    """)
    return


@app.cell
def _():

    # Contribuição LLM: representação parametrizada do CFA.

    def criar_cfa(w, B, tipo="BitVec"):

        if type(w) is not int or w < 2 or w % 2:
            raise ValueError("w deve ser positivo e par.")

        if type(B) is not int or not 1 <= B <= 2**w:
            raise ValueError("B deve pertencer a [1, 2**w].")

        if tipo not in ("BitVec", "Int"):
            raise ValueError("Tipo inválido.")

        M = 2**w - 1

        if tipo == "BitVec":
            largura = w + 2
            sort = z.BitVecSort(largura)

            def constante(v):
                return z.BitVecVal(v, largura)

            le, lt = z.ULE, z.ULT

        else:
            sort = z.IntSort()
            constante = z.IntVal

            def le(a, b):
                return a <= b

            def lt(a, b):
                return a < b

        X = tuple(z.Const(v, sort) for v in ("n", "r", "s", "t"))
        X_next = tuple(z.Const(f"{v}_next", sort) for v in X)

        n, r, s, t = X
        locais = ("system", "loop", "body", "stop", "error")

        atribuicoes = {
            "system": (n, constante(0), constante(1), constante(1)),
            "loop": X,
            "body": (n, r + 1, s + t + 2, t + 2),
            "stop": X,
            "error": X
        }

        transicoes = {
            local: z.And(*[
                v == expr
                for v, expr in zip(X_next, atribuicoes[local])
            ])
            for local in locais
        }

        precondicao = z.And(
            le(constante(0), n),
            le(n, constante(M)),
            lt(n, constante(B))
        )

        dominio_original = z.And(*[
            z.And(le(constante(0), v), le(v, constante(M)))
            for v in X
        ])

        guardas = {
            ("system", "loop"): precondicao,
            ("loop", "body"): le(s, n),
            ("loop", "stop"): lt(n, s),
            ("body", "loop"): le(s, constante(M)),
            ("body", "error"): lt(constante(M), s)
        }

        if tipo == "BitVec":
            n_ext = z.ZeroExt(largura + 1, n)
            r_ext = z.ZeroExt(largura + 1, r)

            postcondicao = z.And(
                z.ULE(r_ext * r_ext, n_ext),
                z.ULT(n_ext, (r_ext + 1) * (r_ext + 1))
            )

        else:
            postcondicao = z.And(
                r >= 0,
                r * r <= n,
                n < (r + 1) * (r + 1)
            )

        def wp(local, Q):
            return z.substitute(Q, *zip(X, atribuicoes[local]))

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
            "estado_inicial": z.And(precondicao, dominio_original),
            "constante": constante,
            "le": le,
            "lt": lt,
            "wp": wp
        }

    return (criar_cfa,)


@app.cell
def _(criar_cfa):

    # Contribuição LLM: apresentação do CFA implementado.

    _cfa = criar_cfa(4, 16, "Int")

    mo.vstack([
        mo.md("### 1.2. CFA para w=4 e B=16"),
        mo.md("As ações seguem a ordem (n, r, s, t)."),
        mo.ui.table([
            {
                "Origem": a,
                "Ação": str(_cfa["atribuicoes"][a]),
                "Destino": b,
                "Guarda": str(guarda)
            }
            for (a, b), guarda in _cfa["guardas"].items()
        ], selection=None)
    ])

    return


@app.cell
def _():
    mo.md(r"""
    ### 1.3. Invariante e fidelidade à precisão original

    Consideramos o invariante à entrada de `loop`:

    $$
    I(X)\equiv D_w(X)\land n<B
    \land t=2r+1
    \land s=(r+1)^2
    \land r^2\leq n
    $$

    **Inicialização.** A ação de `system` estabelece
    $r=0$, $s=1$ e $t=1$. A guarda garante uma entrada
    admissível, pelo que todas as condições de $I$
    são inicialmente satisfeitas.

    **Preservação.** Admitindo $I$ e $s\leq n$:

    $$
    r'=r+1,\qquad t'=t+2=2r'+1
    $$

    $$
    s'=s+t+2=(r+2)^2=(r'+1)^2
    $$

    $$
    (r')^2=s\leq n
    $$

    Como $w$ é par e $(r+1)^2\leq n\leq M$:

    $$
    r'\leq 2^{w/2}-1\leq M
    $$

    $$
    t'=2r'+1\leq 2^{w/2+1}-1\leq M
    $$

    Assim, $r'$ e $t'$ permanecem na precisão original,
    mesmo quando a atualização de $s$ provoca overflow.

    Se $s'\leq M$, o invariante é preservado no regresso
    ao ciclo. Caso contrário, o CFA termina em `error`,
    conservando o resultado excessivo.

    A ação identidade de `loop` preserva o invariante
    nas transferências para `body` e `stop`.

    Esta demonstração justifica a fidelidade dos modelos
    Int e BitVec alargado à precisão original.

    O invariante não é acrescentado às transições:
    a sua validade é demonstrada por indução.

    ### 1.4. Validação SMT

    Para verificar $P\Rightarrow Q$, procuramos um modelo
    para $P\land\neg Q$.

    - `unsat`: a implicação é válida;
    - `sat`: existe um contraexemplo;
    - `unknown`: a verificação é inconclusiva.

    Utilizamos esta metodologia nas quatro alíneas.
    """)
    return


@app.cell
def _():

    # Contribuição LLM: operações simbólicas e validação SMT.
    # Infraestrutura comum às quatro alíneas.

    def invariante_ciclo(cfa):

        n, r, s, t = cfa["X"]

        if cfa["tipo"] == "BitVec":
            n, r, s, t = [
                z.ZeroExt(v.size() + 1, v)
                for v in (n, r, s, t)
            ]

        return z.And(
            cfa["dominio_original"],
            cfa["precondicao"],
            t == 2 * r + 1,
            s == (r + 1) * (r + 1),
            cfa["le"](r * r, n)
        )


    def predicado_next(cfa, predicado):
        return z.substitute(
            predicado, *zip(cfa["X"], cfa["X_next"])
        )


    def estado_concreto(variaveis, valores):

        if len(variaveis) != len(valores):
            raise ValueError("Dimensões incompatíveis.")

        return z.And(*[
            v == valor for v, valor in zip(variaveis, valores)
        ])


    def verificar_smt(nome, formula, esperado=z.unsat, timeout=10000):

        solver = z.Solver()
        solver.set(timeout=timeout)
        solver.add(formula)

        resultado = solver.check()
        detalhe = ""

        if resultado == esperado:
            estado = "OK"

        elif resultado == z.unknown:
            estado = "Inconclusivo"
            detalhe = solver.reason_unknown()

        else:
            estado = "FALHOU"

            if resultado == z.sat:
                detalhe = str(solver.model())

        return {
            "Teste": nome,
            "Esperado": str(esperado),
            "Obtido": str(resultado),
            "Estado": estado,
            "Detalhe": detalhe
        }

    return (
        invariante_ciclo,
        predicado_next,
        estado_concreto,
        verificar_smt
    )


@app.cell
def _(
    criar_cfa,
    estado_concreto,
    invariante_ciclo,
    predicado_next,
    verificar_smt
):

    # Contribuição LLM: regressão estrutural e indutiva do CFA.
    # Mantêm-se as propriedades verificadas nas versões anteriores.

    def validar_cfa(tipo, timeout=5000):

        cfa = criar_cfa(4, 16, tipo)

        X, X_next = cfa["X"], cfa["X_next"]
        n, r, _, _ = X
        T, sw = cfa["transicoes"], cfa["guardas"]

        testes = []

        casos = [
            ("system", (8, 3, 7, 9), (8, 0, 1, 1), "loop"),
            ("loop", (8, 1, 4, 3), (8, 1, 4, 3), "body"),
            ("body", (8, 1, 4, 3), (8, 2, 9, 5), "loop"),
            ("loop", (8, 2, 9, 5), (8, 2, 9, 5), "stop"),
            ("body", (9, 2, 9, 5), (9, 3, 16, 7), "error")
        ]

        # Existência e correção das transições concretas.
        for a, entrada, saida, b in casos:

            contexto = z.And(
                estado_concreto(X, entrada),
                T[a]
            )

            objetivo = z.And(
                estado_concreto(X_next, saida),
                predicado_next(cfa, sw[(a, b)])
            )

            testes.extend([
                (
                    f"{a} -> {b}: existência",
                    z.And(contexto, objetivo),
                    z.sat
                ),
                (
                    f"{a} -> {b}: resultado e guarda",
                    z.And(contexto, z.Not(objetivo)),
                    z.unsat
                )
            ])

        # Complementaridade das guardas.
        for a, b, c in (
            ("loop", "body", "stop"),
            ("body", "loop", "error")
        ):
            testes.append((
                f"Guardas complementares: {a}",
                z.Not(z.Xor(sw[(a, b)], sw[(a, c)])),
                z.unsat
            ))

        # Restrições de entrada e pós-condição.
        restrito = criar_cfa(4, 9, tipo)
        Phi = cfa["postcondicao"]

        testes.extend([
            (
                "Exclusão de n = B",
                z.And(restrito["X"][0] == 9, restrito["precondicao"]),
                z.unsat
            ),
            (
                "Exclusão de n > M",
                z.And(n == 16, cfa["precondicao"]),
                z.unsat
            ),
            (
                "Admissão de n = M",
                z.And(n == 15, cfa["precondicao"]),
                z.sat
            ),
            (
                "Pós-condição válida",
                z.And(n == 15, r == 3, z.Not(Phi)),
                z.unsat
            ),
            (
                "Pós-condição inválida",
                z.And(n == 15, r == 2, Phi),
                z.unsat
            )
        ])

        # Coerência do wp para um predicado arbitrário.
        Q = z.Function(
            f"Q_teste_{tipo}",
            *([cfa["sort"]] * 4),
            z.BoolSort()
        )

        for local in cfa["locais"]:
            testes.append((
                f"Coerência wp: {local}",
                z.And(
                    T[local],
                    z.Xor(cfa["wp"](local, Q(*X)), Q(*X_next))
                ),
                z.unsat
            ))

        return [
            {
                "Tipo": tipo, "w": 4,
                **verificar_smt(nome, formula, esperado, timeout)
            }
            for nome, formula, esperado in testes
        ]


    def validar_invariante(w, tipo, timeout=10000, B=None):

        cfa = criar_cfa(w, 2**w if B is None else B, tipo)

        _, r, s, t = cfa["X"]
        _, rp, sp, tp = cfa["X_next"]

        T, sw = cfa["transicoes"], cfa["guardas"]
        le, constante = cfa["le"], cfa["constante"]
        M = cfa["M"]

        I = invariante_ciclo(cfa)
        Ip = predicado_next(cfa, I)

        contexto = z.And(I, sw[("loop", "body")], T["body"])

        obrigacoes = {
            "Inicialização do invariante": z.And(
                cfa["estado_inicial"],
                T["system"],
                predicado_next(cfa, sw[("system", "loop")]),
                z.Not(Ip)
            ),
            "Preservação após iteração normal": z.And(
                contexto,
                predicado_next(cfa, sw[("body", "loop")]),
                z.Not(Ip)
            ),
            "Limites de r e t": z.And(
                contexto,
                z.Not(z.And(
                    le(constante(0), rp), le(rp, constante(M)),
                    le(constante(0), tp), le(tp, constante(M))
                ))
            )
        }

        for destino in ("body", "stop"):
            obrigacoes[f"Preservação em loop -> {destino}"] = z.And(
                I,
                T["loop"],
                predicado_next(cfa, sw[("loop", destino)]),
                z.Not(Ip)
            )

        if tipo == "BitVec":
            somas_exatas = z.And(
                z.ZeroExt(2, rp) == z.ZeroExt(2, r) + 1,
                z.ZeroExt(2, tp) == z.ZeroExt(2, t) + 2,
                z.ZeroExt(2, sp) == z.ZeroExt(2, s) + z.ZeroExt(2, t) + 2
            )

            obrigacoes["Ausência de truncatura auxiliar"] = z.And(
                cfa["dominio_original"],
                T["body"],
                z.Not(somas_exatas)
            )

        return [
            {
                "Tipo": tipo, "w": w,
                **verificar_smt(nome, formula, timeout=timeout)
            }
            for nome, formula in obrigacoes.items()
        ]

    return (validar_cfa, validar_invariante)


@app.cell
def _():

    botao_regressao = mo.ui.run_button(
        label="Executar validação do CFA"
    )

    botao_regressao
    return (botao_regressao,)


@app.cell
def _(botao_regressao, validar_cfa, validar_invariante):

    mo.stop(not botao_regressao.value)

    resultados_alinea1 = [
        resultado
        for tipo in ("BitVec", "Int")
        for resultado in validar_cfa(tipo)
    ] + [
        resultado
        for tipo in ("BitVec", "Int")
        for w in (2, 4, 6)
        for resultado in validar_invariante(w, tipo)
    ]

    _ok = sum(r["Estado"] == "OK" for r in resultados_alinea1)

    mo.vstack([
        mo.md(f"**Verificações confirmadas: {_ok}/{len(resultados_alinea1)}**"),
        mo.ui.table(resultados_alinea1, selection=None)
    ])

    return (resultados_alinea1,)


@app.cell
def _():
    mo.md(r"""
    ## 2. Sistemas de CHCs

    ### 2.1. Formulação

    Seguindo o Capítulo 4 e a notação do enunciado,
    associamos um predicado desconhecido a cada local:

    $$
    P_\ell,Q_\ell:\mathcal T^4\rightarrow Bool
    $$

    #### Orientação às pré-condições

    O predicado $P_\ell$ refere-se aos dados produzidos
    pela ação do local e estabelece condições suficientes
    para uma continuação segura.

    A inicialização é:

    $$
    Init(X)\Rightarrow wp_{\mathrm{system}}(P_{\mathrm{system}})(X)
    $$

    Para cada ramo $a\rightarrow b$:

    $$
    P_a(X)\land sw_{a,b}(X)\Rightarrow wp_b(P_b)(X)
    $$

    Utilizamos o wp do destino porque $P_b$ se refere
    ao estado após a ação de $b$.

    Por exemplo, no ramo `loop -> body`:

    $$
    P_{\mathrm{loop}}(n,r,s,t)\land s\leq n
    \Rightarrow P_{\mathrm{body}}(n,r+1,s+t+2,t+2)
    $$

    As condições terminais são:

    $$
    P_{\mathrm{stop}}\equiv\Phi,\qquad
    P_{\mathrm{error}}\Rightarrow\bot
    $$

    A equivalência em `stop` é decomposta em duas CHCs.

    #### Orientação às pós-condições

    O predicado $Q_\ell$ representa uma aproximação
    dos estados acessíveis antes da ação do local.

    A condição inicial é:

    $$
    Q_{\mathrm{system}}\equiv Init
    $$

    Para cada ramo $a\rightarrow b$:

    $$
    Q_a(X)\land T_a(X,X')\land sw_{a,b}(X')
    \Rightarrow Q_b(X')
    $$

    Utilizamos a transição da origem e a guarda no
    estado seguinte, evitando implementar explicitamente
    o strongest post-condition.

    As condições terminais são:

    $$
    Q_{\mathrm{stop}}\land\neg\Phi\Rightarrow\bot
    $$

    $$
    Q_{\mathrm{error}}\Rightarrow\bot
    $$

    Cada sistema possui cinco predicados e nove CHCs.
    Todas as variáveis de estado são universalmente
    quantificadas.

    As implicações são suficientes para estabelecer
    segurança e correção parcial. As equivalências
    são mantidas nas condições de fronteira indicadas.

    O invariante da primeira alínea não é fornecido
    ao Spacer nestes sistemas.
    """)
    return


@app.cell
def _(predicado_next):

    # Contribuição LLM: construção dos sistemas de CHCs.

    def chcs_pre(cfa):

        X = cfa["X"]
        wp = cfa["wp"]
        Init, Phi = cfa["estado_inicial"], cfa["postcondicao"]

        P = {
            local: z.Function(
                f"P_{local}", *([cfa["sort"]] * 4), z.BoolSort()
            )
            for local in cfa["locais"]
        }

        clausulas = {
            "Inicialização": z.ForAll(X, z.Implies(
                Init, wp("system", P["system"](*X))
            ))
        }

        for (a, b), guarda in cfa["guardas"].items():
            clausulas[f"{a} -> {b}"] = z.ForAll(X, z.Implies(
                z.And(P[a](*X), guarda),
                wp(b, P[b](*X))
            ))

        clausulas.update({
            "stop: correção": z.ForAll(X, z.Implies(
                z.And(P["stop"](*X), z.Not(Phi)), False
            )),
            "stop: fronteira": z.ForAll(X, z.Implies(
                Phi, P["stop"](*X)
            )),
            "error: segurança": z.ForAll(X, z.Implies(
                P["error"](*X), False
            ))
        })

        return {
            "orientacao": "Pré",
            "cfa": cfa,
            "predicados": P,
            "clausulas": clausulas
        }


    def chcs_pos(cfa):

        X, X_next = cfa["X"], cfa["X_next"]
        Init, Phi = cfa["estado_inicial"], cfa["postcondicao"]
        T = cfa["transicoes"]

        Q = {
            local: z.Function(
                f"Q_{local}", *([cfa["sort"]] * 4), z.BoolSort()
            )
            for local in cfa["locais"]
        }

        clausulas = {
            "Inicialização": z.ForAll(X, z.Implies(
                Init, Q["system"](*X)
            )),
            "system: fronteira": z.ForAll(X, z.Implies(
                z.And(Q["system"](*X), z.Not(Init)), False
            ))
        }

        for (a, b), guarda in cfa["guardas"].items():
            clausulas[f"{a} -> {b}"] = z.ForAll(
                X + X_next,
                z.Implies(
                    z.And(
                        Q[a](*X),
                        T[a],
                        predicado_next(cfa, guarda)
                    ),
                    Q[b](*X_next)
                )
            )

        clausulas.update({
            "stop: correção": z.ForAll(X, z.Implies(
                z.And(Q["stop"](*X), z.Not(Phi)), False
            )),
            "error: segurança": z.ForAll(X, z.Implies(
                Q["error"](*X), False
            ))
        })

        return {
            "orientacao": "Pós",
            "cfa": cfa,
            "predicados": Q,
            "clausulas": clausulas
        }

    return (chcs_pre, chcs_pos)


@app.cell
def _():
    mo.md(r"""
    ### 2.2. Resolução e validação dos certificados

    Utilizamos `SolverFor("HORN")` para resolver as CHCs.

    - `sat`: existe uma interpretação dos predicados
      que satisfaz o sistema;
    - `unsat`: não existe uma interpretação que satisfaça
      as obrigações;
    - `unknown`: a consulta é inconclusiva.

    Nos sistemas de segurança, procuramos um contraexemplo
    concreto quando obtemos `unsat`, limitando a pesquisa
    às primeiras 256 entradas admissíveis.

    Para validar independentemente um modelo $\mathcal M$,
    substituímos as interpretações em cada cláusula $C_i$
    e verificamos:

    $$
    SAT(\neg C_i[\mathcal M])=unsat
    $$

    Abrimos os quantificadores utilizando constantes
    simbólicas novas e substituímos cada aplicação dos
    predicados com os seus argumentos efetivos.

    Não utilizamos model completion, nem aceitamos
    predicados desconhecidos ou símbolos livres não
    autorizados na fórmula instanciada.

    Um certificado é validado apenas quando todas
    as cláusulas forem confirmadas.

    O mesmo validador aceita interpretações explícitas,
    necessárias para a prova alternativa de terminação.
    """)
    return


@app.cell
def _():

    # Contribuição LLM: execução concreta independente do CFA.

    def executar_programa(n, w):

        M = 2**w - 1

        if not 0 <= n <= M:
            raise ValueError("Entrada fora do domínio.")

        r, s, t = 0, 1, 1

        traco = [
            ("system", n, 0, 0, 0),
            ("loop", n, r, s, t)
        ]

        while s <= n:

            traco.append(("body", n, r, s, t))

            r, t = r + 1, t + 2
            s = s + t

            if s > M:
                traco.append(("error", n, r, s, t))
                return "overflow", r, traco

            traco.append(("loop", n, r, s, t))

        traco.append(("stop", n, r, s, t))

        if not r * r <= n < (r + 1) * (r + 1):
            return "asserção", r, traco

        return "stop", r, traco


    def procurar_contraexemplo(cfa, max_entradas=256):

        for n in range(min(cfa["B"], max_entradas)):
            estado, _, traco = executar_programa(n, cfa["w"])

            if estado != "stop":
                return {"n": n, "motivo": estado, "traco": traco}

        return None

    return (executar_programa, procurar_contraexemplo)


@app.cell
def _(procurar_contraexemplo):

    # Contribuição LLM: resolução HORN e recolha de diagnósticos.

    def spacer(chcs, timeout=10000, procurar_ce=True):

        resultado = {
            "estado": None,
            "modelo": None,
            "tempo": None,
            "motivo": "",
            "contraexemplo": None,
            "timeout_ms": timeout
        }

        try:
            solver = z.SolverFor("HORN")
            solver.set(timeout=timeout)
            solver.add(list(chcs["clausulas"].values()))

            inicio = perf_counter()

            try:
                estado = solver.check()
            finally:
                resultado["tempo"] = perf_counter() - inicio

            resultado["estado"] = str(estado)

            if estado == z.sat:
                try:
                    resultado["modelo"] = solver.model()
                except z.Z3Exception as erro:
                    resultado["motivo"] = str(erro)

            elif estado == z.unsat and procurar_ce:
                resultado["contraexemplo"] = procurar_contraexemplo(
                    chcs["cfa"]
                )

                if resultado["contraexemplo"] is None:
                    resultado["motivo"] = "Sem contraexemplo na pesquisa limitada."

            elif estado == z.unknown:
                resultado["motivo"] = solver.reason_unknown()

        except z.Z3Exception as erro:
            resultado["estado"] = "erro"
            resultado["motivo"] = str(erro)

        return resultado

    return (spacer,)


@app.cell
def _(verificar_smt):

    # Contribuição LLM: validação independente dos certificados.
    # Preserva o mecanismo de expansão e os diagnósticos da v0.4.

    def validar_modelo(chcs, modelo=None, timeout=10000, certificado=None):

        inicio = perf_counter()
        interpretacoes = {}
        assercoes = {}
        erros = {}
        resultados = []

        X = chcs["cfa"]["X"]
        origem = "Explícito" if certificado is not None else "Spacer"

        def simbolos_validos(expr, permitidos, ligados=()):

            if z.is_quantifier(expr):
                if not (expr.is_forall() or expr.is_exists()):
                    return False

                tipos = tuple(
                    expr.var_sort(i)
                    for i in reversed(range(expr.num_vars()))
                )

                return simbolos_validos(
                    expr.body(), permitidos, tipos + ligados
                )

            if z.is_var(expr):
                indice = z.get_var_index(expr)

                return (
                    0 <= indice < len(ligados)
                    and expr.sort().eq(ligados[indice])
                )

            if not z.is_app(expr):
                return False

            if expr.decl().kind() == z.Z3_OP_UNINTERPRETED:
                return any(z.eq(expr, v) for v in permitidos)

            return all(
                simbolos_validos(filho, permitidos, ligados)
                for filho in expr.children()
            )

        # Extração das interpretações com argumentos arbitrários.
        for local, predicado in chcs["predicados"].items():

            args = tuple(
                z.FreshConst(predicado.domain(i))
                for i in range(predicado.arity())
            )

            expr = None

            try:
                if certificado is not None:
                    expr = z.substitute(
                        certificado[local], *zip(X, args)
                    )

                elif modelo is not None:
                    expr = modelo.eval(
                        predicado(*args), model_completion=False
                    )

                else:
                    raise ValueError("Modelo não disponível.")

                expr = z.simplify(expr)

                if not simbolos_validos(expr, args):
                    raise ValueError("Interpretação incompleta ou não suportada.")

                interpretacoes[predicado] = (args, expr)
                assercoes[local] = z.substitute(expr, *zip(args, X))

            except (z.Z3Exception, ValueError, AttributeError, KeyError) as erro:
                erros[local] = f"{erro} | Expressão: {expr}"

        # Substituição das aplicações pelos corpos das interpretações.
        def expandir(expr):

            if not z.is_app(expr):
                raise ValueError("Expressão não suportada.")

            declaracao = expr.decl()

            if declaracao in interpretacoes:
                args, corpo = interpretacoes[declaracao]
                return z.substitute(corpo, *zip(args, expr.children()))

            if expr.num_args() == 0:
                return expr

            return declaracao(*[
                expandir(filho) for filho in expr.children()
            ])

        # Validação individual das cláusulas.
        for nome, clausula in chcs["clausulas"].items():

            try:
                livres = tuple(
                    z.FreshConst(clausula.var_sort(i))
                    for i in range(clausula.num_vars())
                )

                # Var(0) corresponde à última variável ligada.
                formula = z.substitute_vars(
                    clausula.body(), *reversed(livres)
                )

                formula = expandir(formula)

                if not simbolos_validos(formula, livres):
                    raise ValueError("Símbolos não substituídos na cláusula.")

                resultado = verificar_smt(
                    nome, z.Not(formula), z.unsat, timeout
                )

            except (z.Z3Exception, ValueError) as erro:
                resultado = {
                    "Teste": nome,
                    "Esperado": "unsat",
                    "Obtido": "—",
                    "Estado": "Inconclusivo",
                    "Detalhe": str(erro)
                }

            resultados.append(resultado)

        if any(r["Estado"] == "FALHOU" for r in resultados):
            estado = "Inválido"

        elif (
            not erros
            and len(assercoes) == len(chcs["predicados"])
            and all(r["Estado"] == "OK" for r in resultados)
        ):
            estado = "Validado"

        else:
            estado = "Inconclusivo"

        return {
            "estado": estado,
            "origem": origem,
            "assercoes": assercoes,
            "clausulas": resultados,
            "erros_extracao": erros,
            "tempo": perf_counter() - inicio
        }

    return (validar_modelo,)

@app.cell
def _(validar_modelo):

    # Contribuição LLM: regressão do validador
    # com interpretações quantificadas.

    _x, _y, _v, _c = z.Ints("x_teste y_teste v_teste c_teste")
    _P = z.Function("P_teste_quant", z.IntSort(), z.BoolSort())

    _sistema = {
        "cfa": {"X": (_x,)},
        "predicados": {"P": _P},
        "clausulas": {
            "Inclusão dos pares": z.ForAll(
                [_x], _P(2 * _x)
            ),
            "Exclusão dos ímpares": z.ForAll(
                [_x], z.Implies(_P(2 * _x + 1), False)
            )
        }
    }

    _casos = [
        (
            "Existencial válido",
            z.Exists([_y], _x == 2 * _y),
            "Validado"
        ),
        (
            "Certificado inválido",
            z.Exists([_y], _x == 2 * _y + 1),
            "Inválido"
        ),
        (
            "Quantificadores aninhados",
            z.Exists(
                [_y],
                z.ForAll([_v], _x + _v == 2 * _y + _v)
            ),
            "Validado"
        ),
        (
            "Símbolo livre não autorizado",
            z.Exists([_y], _x == 2 * _y + _c),
            "Inconclusivo"
        ),
        (
            "Índice sem ligação",
            _x == z.Var(0, z.IntSort()),
            "Inconclusivo"
        )
    ]

    resultados_validador = []

    for _nome, _expr, _esperado in _casos:

        _resultado = validar_modelo(
            _sistema,
            certificado={"P": _expr}
        )

        _obtido = _resultado["estado"]

        resultados_validador.append({
            "Teste": _nome,
            "Esperado": _esperado,
            "Obtido": _obtido,
            "Estado": "OK" if _obtido == _esperado else "FALHOU"
        })

    mo.vstack([
        mo.md("### Testes do validador de certificados"),
        mo.ui.table(resultados_validador, selection=None)
    ])

    return (resultados_validador,)

@app.cell
def _(criar_cfa, chcs_pre, chcs_pos, spacer, validar_modelo):

    # Contribuição LLM: execução e registo comum das consultas CHC.

    def executar_caso(w, B, tipo, orientacao, timeout=10000):

        cfa = criar_cfa(w, B, tipo)
        geradores = {"Pré": chcs_pre, "Pós": chcs_pos}

        inicio = perf_counter()
        sistema = geradores[orientacao](cfa)
        tempo_geracao = perf_counter() - inicio

        resolucao = spacer(sistema, timeout)
        validacao = None

        if resolucao["estado"] == "sat":
            validacao = validar_modelo(
                sistema, resolucao["modelo"], timeout
            )

        return {
            "w": w,
            "B": B,
            "tipo": tipo,
            "orientacao": orientacao,
            "sistema": sistema,
            "resolucao": resolucao,
            "validacao": validacao,
            "tempo_geracao": tempo_geracao
        }


    def diagnostico_validacao(validacao):

        if validacao is None:
            return ""

        return "; ".join(
            [
                f"{local}: {erro}"
                for local, erro in validacao["erros_extracao"].items()
            ] + [
                f"{c['Teste']}: {c['Detalhe']}"
                for c in validacao["clausulas"]
                if c["Estado"] != "OK"
            ]
        )


    def linha_resultado(caso):

        r, v = caso["resolucao"], caso["validacao"]
        ce = r["contraexemplo"]

        return {
            "w": caso["w"],
            "B": caso["B"],
            "Tipo": caso["tipo"],
            "Orientação": caso["orientacao"],
            "Estado": r["estado"],
            "Modelo obtido": r["modelo"] is not None,
            "Validação": v["estado"] if v else "—",
            "Geração (s)": caso["tempo_geracao"],
            "Resolução (s)": r["tempo"],
            "Validação (s)": v["tempo"] if v else None,
            "Timeout (ms)": r["timeout_ms"],
            "Contraexemplo n": ce["n"] if ce else None,
            "Motivo": r["motivo"],
            "Diagnóstico validação": diagnostico_validacao(v)
        }

    return (executar_caso, linha_resultado, diagnostico_validacao)


@app.cell
def _():
    mo.md(r"""
    ### 2.3. Testes e metodologia experimental

    Os testes essenciais consideram $w=4$, com $B=4$
    (seguro) e $B=16$ (inseguro, por exemplo para $n=9$),
    nas duas teorias e orientações.

    As experiências de desempenho utilizam:

    $$
    w\in\{2,4,6,8\},\qquad B\in\{2^{w-2},2^w\}
    $$

    Cada consulta utiliza um solver novo e timeout de
    10 segundos. Os restantes parâmetros são os valores
    por omissão do solver.

    Medimos separadamente a geração das CHCs, a chamada
    `solver.check()` e a validação dos certificados.
    Cada cláusula dispõe de um timeout próprio.

    A exploração compreende 32 configurações. Opcionalmente,
    realizamos três repetições das configurações decididas.
    Calculamos a mediana apenas quando os resultados das
    três repetições concordam com o resultado inicial.

    As multiplicações da pós-condição podem dificultar
    a resolução em BitVec e introduzem aritmética não
    linear no modelo Int.

    Um timeout representa um limite observado nas condições
    experimentais utilizadas, não uma impossibilidade
    definitiva de resolver o sistema.
    """)
    return


@app.cell
def _():

    mo.md(f"""
    #### Ambiente experimental

    - Python: {platform.python_version()}
    - Marimo: {version("marimo")}
    - Z3: {z.get_full_version()}
    - Sistema: {platform.platform()}
    - Processador: {platform.processor() or "Não identificado"}
    - Arquitetura: {platform.machine()}
    - Timeout por consulta: 10000 ms
    """)

    return


@app.cell
def _():

    botao_testes_alinea2 = mo.ui.run_button(
        label="Executar testes essenciais das CHCs"
    )

    botao_testes_alinea2
    return (botao_testes_alinea2,)


@app.cell
def _(botao_testes_alinea2, executar_caso, linha_resultado):

    mo.stop(not botao_testes_alinea2.value)

    casos_essenciais = [
        executar_caso(4, B, tipo, orientacao)
        for B in (4, 16)
        for tipo in ("BitVec", "Int")
        for orientacao in ("Pré", "Pós")
    ]

    _linhas = []
    _certificados = []
    _tracos = []

    for _caso in casos_essenciais:

        _linha = linha_resultado(_caso)
        _esperado = "sat" if _caso["B"] == 4 else "unsat"
        _sistema = _caso["sistema"]
        _v = _caso["validacao"]
        _ce = _caso["resolucao"]["contraexemplo"]

        _id = f"B={_caso['B']} | {_caso['tipo']} | {_caso['orientacao']}"

        if (
            len(_sistema["clausulas"]) != 9
            or len(_sistema["predicados"]) != 5
            or _linha["Estado"] == "erro"
        ):
            _teste = "FALHOU"

        elif _linha["Estado"] == "unknown":
            _teste = "Inconclusivo"

        elif _linha["Estado"] != _esperado:
            _teste = "FALHOU"

        elif _esperado == "sat":
            _teste = {
                "Validado": "OK",
                "Inválido": "FALHOU"
            }.get(_linha["Validação"], "Inconclusivo")

        else:
            _teste = "OK" if _ce else "Inconclusivo"

        _linhas.append({
            **_linha,
            "Esperado": _esperado,
            "Teste": _teste
        })

        if _v:
            _certificados.append(mo.md(
                f"**{_id} — {_v['estado']}**"
            ))

            _certificados.append(mo.ui.table([
                {"Local": local, "Asserção": str(expr)}
                for local, expr in _v["assercoes"].items()
            ], selection=None) if _v["assercoes"] else mo.md(
                "Sem asserções extraídas."
            ))

            _certificados.append(
                mo.ui.table(_v["clausulas"], selection=None)
            )

            if _v["estado"] != "Validado":
                _certificados.append(mo.plain(
                    str(_caso["resolucao"]["modelo"])
                ))

        if _ce:
            _tracos.extend([
                {
                    "Caso": _id, "Passo": i,
                    "Local": local,
                    "n": n, "r": r, "s": s, "t": t
                }
                for i, (local, n, r, s, t)
                in enumerate(_ce["traco"])
            ])

    mo.vstack([
        mo.ui.table(_linhas, selection=None),

        mo.accordion({
            "Certificados e validação das cláusulas":
                mo.vstack(_certificados) if _certificados
                else mo.md("Sem certificados disponíveis."),

            "Contraexemplos concretos":
                mo.ui.table(_tracos, selection=None) if _tracos
                else mo.md("Sem contraexemplos disponíveis.")
        })
    ])

    return (casos_essenciais,)


@app.cell
def _():

    repetir_experiencias = mo.ui.checkbox(
        value=False,
        label="Efetuar três repetições adicionais"
    )

    botao_experiencias = mo.ui.run_button(
        label="Executar experiências de desempenho"
    )

    mo.vstack([repetir_experiencias, botao_experiencias])

    return (repetir_experiencias, botao_experiencias)


@app.cell
def _(
    botao_experiencias,
    repetir_experiencias,
    executar_caso,
    linha_resultado
):

    # Contribuição LLM: exploração e repetições.
    # Uma única tabela conserva os resultados individuais.

    mo.stop(not botao_experiencias.value)

    resultados_desempenho = []

    for _w in (2, 4, 6, 8):
        for _B in (2**(_w - 2), 2**_w):
            for _tipo in ("BitVec", "Int"):
                for _orientacao in ("Pré", "Pós"):

                    _args = (_w, _B, _tipo, _orientacao)
                    _inicial = linha_resultado(executar_caso(*_args))

                    _reps = []

                    if (
                        repetir_experiencias.value
                        and _inicial["Estado"] in ("sat", "unsat")
                    ):
                        _reps = [
                            linha_resultado(executar_caso(*_args))
                            for _ in range(3)
                        ]

                    _tempos = [r["Resolução (s)"] for r in _reps]
                    _comparaveis = (
                        len(_reps) == 3
                        and all(
                            r["Estado"] == _inicial["Estado"]
                            for r in _reps
                        )
                        and all(t is not None for t in _tempos)
                    )

                    resultados_desempenho.append({
                        **_inicial,
                        "Repetição": 0,
                        "Mediana (s)": median(_tempos) if _comparaveis else None
                    })

                    resultados_desempenho.extend([
                        {
                            **resultado,
                            "Repetição": i,
                            "Mediana (s)": None
                        }
                        for i, resultado in enumerate(_reps, 1)
                    ])

    mo.ui.table(resultados_desempenho, selection=None)

    return (resultados_desempenho,)


@app.cell
def _():
    mo.md(r"""
    ## 3. Limite máximo de segurança

    ### 3.1. Dedução e demonstração

    Seja $k=2^{w/2}$. Então $M=k^2-1$.

    Pelo invariante, $s=(r+1)^2$ percorre os quadrados
    perfeitos. O maior quadrado representável é $(k-1)^2$;
    o seguinte, $k^2$, excede $M$.

    Como o corpo é executado quando $s\leq n$, a primeira
    entrada com overflow é $(k-1)^2$.

    Sendo $B$ um limite exclusivo:

    $$
    \boxed{B_{\max}(w)=(2^{w/2}-1)^2}
    $$

    A maior entrada individual segura é $B_{\max}-1$.

    **Segurança para $B=B_{\max}$.**

    Num estado acessível à entrada de `body`:

    $$
    (r+1)^2=s\leq n<(k-1)^2
    $$

    Como as variáveis são inteiras não negativas:

    $$
    r+2\leq k-1
    $$

    Logo:

    $$
    s'=(r+2)^2\leq(k-1)^2\leq M
    $$

    A guarda do ramo para `error` é falsa.

    **Insegurança para $B=B_{\max}+1$.**

    A entrada $n=(k-1)^2$ passa a ser admissível.

    O programa alcança, sem overflow:

    $$
    r=k-2,\quad s=(k-1)^2,\quad t=2k-3
    $$

    Como $s=n$, executa mais uma iteração:

    $$
    r'=k-1,\qquad t'=2k-1
    $$

    $$
    s'=(k-1)^2+2k-1=k^2=M+1
    $$

    O local `error` é alcançado. O mesmo contraexemplo
    permanece admissível para qualquer B superior,
    demonstrando a maximalidade do limite.

    ### 3.2. Metodologia de verificação

    Reutilizamos as CHCs em BitVec, orientadas às
    pós-condições, com $B=B_{\max}$ e $B=B_{\max}+1$.

    A escolha evita a aritmética inteira não linear
    do modelo Int. Não pressupõe superioridade experimental.

    Se o caso seguro não possuir um certificado validado,
    recorremos à demonstração indutiva do Capítulo 4.

    Além da inicialização e preservação de $I_B$,
    verificamos a insatisfatibilidade de:

    $$
    I_B(X)\land s\leq n\land T_{\mathrm{body}}(X,X')
    \land sw_{\mathrm{body,error}}(X')
    $$

    e, para a correção parcial:

    $$
    I_B(X)\land s>n\land\neg\Phi(X)
    $$

    No caso inseguro, executamos a entrada crítica e
    verificamos formalmente cada passo do traço:

    $$
    X=X_i\land X'=X_{i+1}\land
    T_a(X,X')\land sw_{a,b}(X')
    $$

    Cada consulta deve ser satisfazível. Verificamos também
    a condição inicial, a existência dos ramos, os limites
    dos valores concretos e a chegada a `error`.

    Um traço válido demonstra a insegurança mesmo quando
    o Spacer não consegue decidir as CHCs.

    Executamos ainda todas as entradas das precisões
    $w\in\{2,4,6,8,10,12\}$, comparando os resultados
    sem overflow com `math.isqrt(n)` e confirmando:

    $$
    overflow(n)\iff n\geq B_{\max}(w)
    $$

    Os resultados do Spacer permanecem distintos das
    conclusões obtidas por outras metodologias.
    """)
    return


@app.cell
def _(executar_programa):

    # Contribuição LLM: limite máximo e validação exaustiva.

    def B_max(w):

        if type(w) is not int or w < 2 or w % 2:
            raise ValueError("w deve ser positivo e par.")

        return (2**(w // 2) - 1)**2


    def validar_exaustivamente(w):

        inicio = perf_counter()
        limite = B_max(w)

        seguros = 0
        overflows = 0
        primeiro_overflow = None
        falhas = []

        for n in range(2**w):

            estado, r, _ = executar_programa(n, w)

            if estado == "overflow":
                overflows += 1

                if primeiro_overflow is None:
                    primeiro_overflow = n

            elif estado == "stop":
                seguros += 1

            if estado != "overflow":
                if estado != "stop" or r != isqrt(n):
                    falhas.append((n, "Resultado incorreto"))

            if (estado == "overflow") != (n >= limite):
                falhas.append((n, "Overflow inesperado ou ausente"))

        return {
            "w": w,
            "B_max": limite,
            "Entradas": 2**w,
            "Seguras": seguros,
            "Overflows": overflows,
            "Primeiro overflow": primeiro_overflow,
            "Falhas": len(falhas),
            "Detalhe": str(falhas[:5]),
            "Estado": (
                "OK" if not falhas and primeiro_overflow == limite
                else "FALHOU"
            ),
            "Tempo (s)": perf_counter() - inicio
        }

    return (B_max, validar_exaustivamente)


@app.cell
def _(
    estado_concreto,
    predicado_next,
    verificar_smt,
    invariante_ciclo,
    validar_invariante
):

    # Contribuição LLM: validação formal dos traços e prova indutiva.

    def validar_traco(cfa, traco, timeout=10000):

        if not traco or traco[0][0] != "system":
            return "Inválido", "Local inicial incorreto."

        if traco[-1][0] != "error":
            return "Inválido", "O traço não termina em error."

        X, X_next = cfa["X"], cfa["X_next"]
        T, sw = cfa["transicoes"], cfa["guardas"]

        # Verificar a representabilidade antes da conversão.
        for i, estado in enumerate(traco):

            local, *valores = estado

            if local not in cfa["locais"] or len(valores) != len(X):
                return "Inválido", f"Estado mal formado no passo {i}."

            for j, (variavel, valor) in enumerate(zip(X, valores)):

                if type(valor) is not int or valor < 0:
                    return "Inválido", f"Valor inválido no passo {i}."

                if z.is_bv(variavel) and valor >= 2**variavel.size():
                    return "Inválido", f"Truncatura no passo {i}."

                if valor > cfa["M"] and not (local == "error" and j == 2):
                    return "Inválido", f"Domínio violado no passo {i}."

        resultados = [
            verificar_smt(
                "Estado inicial",
                z.And(
                    cfa["estado_inicial"],
                    estado_concreto(X, traco[0][1:])
                ),
                z.sat,
                timeout
            )
        ]

        for i, (atual, seguinte) in enumerate(zip(traco, traco[1:])):

            a, *entrada = atual
            b, *saida = seguinte

            if (a, b) not in sw:
                return "Inválido", f"Ramo inexistente: {a} -> {b}."

            resultados.append(verificar_smt(
                f"Passo {i}: {a} -> {b}",
                z.And(
                    estado_concreto(X, entrada),
                    estado_concreto(X_next, saida),
                    T[a],
                    predicado_next(cfa, sw[(a, b)])
                ),
                z.sat,
                timeout
            ))

        falhas = [r for r in resultados if r["Estado"] != "OK"]

        if falhas:
            estado = (
                "Inválido" if any(r["Estado"] == "FALHOU" for r in falhas)
                else "Inconclusivo"
            )
            return estado, str(falhas)

        return "Validado", f"{len(traco) - 1} transições verificadas."


    def provar_seguranca_indutiva(cfa, timeout=10000):

        resultados = validar_invariante(
            cfa["w"], cfa["tipo"], timeout, B=cfa["B"]
        )

        I = invariante_ciclo(cfa)
        sw = cfa["guardas"]

        obrigacoes = {
            "Inacessibilidade de error": z.And(
                I,
                sw[("loop", "body")],
                cfa["transicoes"]["body"],
                predicado_next(cfa, sw[("body", "error")])
            ),
            "Correção parcial em stop": z.And(
                I,
                sw[("loop", "stop")],
                z.Not(cfa["postcondicao"])
            )
        }

        resultados.extend([
            {
                "Tipo": cfa["tipo"], "w": cfa["w"],
                **verificar_smt(nome, formula, timeout=timeout)
            }
            for nome, formula in obrigacoes.items()
        ])

        return resultados

    return (validar_traco, provar_seguranca_indutiva)


@app.cell
def _():

    botao_alinea3 = mo.ui.run_button(
        label="Executar provas e validações de segurança"
    )

    botao_alinea3
    return (botao_alinea3,)


@app.cell
def _(
    botao_alinea3,
    B_max,
    executar_caso,
    executar_programa,
    validar_exaustivamente,
    validar_traco,
    provar_seguranca_indutiva,
    linha_resultado
):

    # Contribuição LLM: verificação computacional do limite.

    mo.stop(not botao_alinea3.value)

    resultados_exaustivos = []
    resultados_seguranca = []
    obrigacoes_alinea3 = []
    tracos_alinea3 = []
    diagnosticos_alinea3 = []

    for _w in (2, 4, 6, 8, 10, 12):

        _B = B_max(_w)
        resultados_exaustivos.append(validar_exaustivamente(_w))

        for _limite in (_B, _B + 1):

            _caso = executar_caso(_w, _limite, "BitVec", "Pós")
            _cfa = _caso["sistema"]["cfa"]
            _res = _caso["resolucao"]
            _val = _caso["validacao"]

            _linha = linha_resultado(_caso)
            _prova = "Inconclusiva"
            _metodo = "—"
            _detalhe = ""

            if _limite == _B:

                if _val and _val["estado"] == "Validado":
                    _prova, _metodo = "Seguro", "CHCs"

                elif _res["estado"] == "unsat":
                    _prova = "Contradição a investigar"

                else:
                    _metodo = "Indução"
                    _obrigacoes = provar_seguranca_indutiva(_cfa)

                    obrigacoes_alinea3.extend([
                        {"B": _limite, **r} for r in _obrigacoes
                    ])

                    if all(r["Estado"] == "OK" for r in _obrigacoes):
                        _prova = "Seguro"

                    elif any(r["Estado"] == "FALHOU" for r in _obrigacoes):
                        _prova = "Obrigação indutiva falhada"

            else:

                _estado, _, _traco = executar_programa(_B, _w)
                _validade, _detalhe = validar_traco(_cfa, _traco)
                _metodo = "Traço concreto"

                if _estado == "overflow" and _validade == "Validado":
                    _prova = "Inseguro"

                if _res["estado"] == "sat" and _prova == "Inseguro":
                    _prova = "Contradição a investigar"

                tracos_alinea3.append({
                    "w": _w, "B": _limite, "n": _B,
                    "Validação": _validade,
                    "Passos": len(_traco) - 1,
                    "Traço": _traco,
                    "Detalhe": _detalhe
                })

            if _res["estado"] == "sat" and (
                _val is None or _val["estado"] != "Validado"
            ):
                diagnosticos_alinea3.append({
                    "w": _w, "B": _limite,
                    "Modelo bruto": str(_res["modelo"]),
                    "Diagnóstico": _linha["Diagnóstico validação"]
                })

            resultados_seguranca.append({
                **_linha,
                "Esperado": "sat" if _limite == _B else "unsat",
                "Conclusão": _prova,
                "Método": _metodo,
                "Detalhe": _detalhe
            })

    mo.vstack([
        mo.md("### 3.3. Validação exaustiva"),
        mo.ui.table(resultados_exaustivos, selection=None),

        mo.md("### 3.4. Segurança e insegurança"),
        mo.ui.table(resultados_seguranca, selection=None),

        mo.md("#### Traços de erro validados"),
        mo.ui.table([
            {k: v for k, v in item.items() if k != "Traço"}
            for item in tracos_alinea3
        ], selection=None),

        mo.accordion({
            "Obrigações indutivas":
                mo.ui.table(obrigacoes_alinea3, selection=None)
                if obrigacoes_alinea3 else mo.md("Indução não utilizada."),

            "Traço de erro para w=4":
                mo.ui.table([
                    {
                        "Passo": i, "Local": local,
                        "n": n, "r": r, "s": s, "t": t
                    }
                    for item in tracos_alinea3
                    if item["w"] == 4
                    for i, (local, n, r, s, t) in enumerate(item["Traço"])
                ], selection=None),

            "Diagnósticos dos certificados":
                mo.ui.table(diagnosticos_alinea3, selection=None)
                if diagnosticos_alinea3 else mo.md("Sem diagnósticos.")
        })
    ])

    return (
        resultados_exaustivos,
        resultados_seguranca,
        obrigacoes_alinea3,
        tracos_alinea3,
        diagnosticos_alinea3
    )


@app.cell
def _():
    mo.md(r"""
    ## 4. Terminação

    ### 4.1. Função de ranking

    Consideramos $B=2^w$, incluindo todas as entradas
    representáveis, mesmo as que provocam overflow.

    Seja $k=2^{w/2}$. Definimos:

    $$
    \boxed{\rho(X)=k-1-r}
    $$

    A função assume valores nos números naturais,
    um conjunto bem fundado relativamente à ordem
    estritamente decrescente.

    Após a inicialização, $r=0$ e $\rho(X)=k-1$.

    Pelo invariante:

    $$
    (r+1)^2=s\leq M=k^2-1
    $$

    Logo, nos estados acessíveis do ciclo:

    $$
    r\leq k-2,\qquad\rho(X)\geq1
    $$

    A execução do corpo estabelece $r'=r+1\leq k-1$:

    $$
    \rho(X')=k-1-(r+1)=\rho(X)-1\geq0
    $$

    Portanto:

    $$
    0\leq\rho(X')<\rho(X)
    $$

    A propriedade inclui a última iteração com overflow.

    A transferência `loop -> body` utiliza a identidade.
    Contudo, todo o percurso do único ciclo do CFA
    executa necessariamente `body`.

    Uma execução infinita produziria uma sequência infinita
    estritamente decrescente de naturais, o que é impossível.

    As ações são totais, as guardas de loop e body são
    complementares e a guarda inicial é satisfeita pelas
    entradas admissíveis. Assim, não existem bloqueios
    acessíveis em locais não terminais.

    Todas as execuções admissíveis terminam em `stop`
    ou `error`. O máximo de execuções do corpo é:

    $$
    2^{w/2}-1
    $$

    Nas execuções seguras, o máximo é $2^{w/2}-2$.

    Utilizamos Int para evitar underflow modular na
    expressão do ranking. A fidelidade à precisão original
    foi demonstrada na primeira alínea.

    ### 4.2. CHCs de terminação

    Conservamos as sete cláusulas de acessibilidade
    de `chcs_pos`, removendo as duas obrigações terminais
    de segurança e correção parcial.

    Acrescentamos:

    $$
    Q_{\mathrm{loop}}(X)\land\rho(X)<0
    \Rightarrow\bot
    $$

    $$
    Q_{\mathrm{body}}(X)\land T_{\mathrm{body}}(X,X')
    \land\rho(X')<0\Rightarrow\bot
    $$

    $$
    Q_{\mathrm{body}}(X)\land T_{\mathrm{body}}(X,X')
    \land\rho(X')\geq\rho(X)\Rightarrow\bot
    $$

    O sistema possui dez CHCs e cinco predicados.

    Se a inferência automática ou a validação do
    modelo ficar inconclusiva, utilizamos o certificado:

    $$
    \begin{aligned}
    Q_{\mathrm{system}}&=Init\\
    Q_{\mathrm{loop}}&=I\\
    Q_{\mathrm{body}}&=I\land s\leq n\\
    Q_{\mathrm{stop}}&=I\land s>n\\
    Q_{\mathrm{error}}&=\top
    \end{aligned}
    $$

    Validamos todas as cláusulas com o mecanismo
    independente da segunda alínea.

    Escolhemos ranking em vez de look-aheads porque
    já conhecemos uma medida decrescente em cada
    iteração, evitando uma nova construção de verificação.

    Alcançar `error` não constitui um contraexemplo
    à terminação. Um resultado `unsat` neste sistema
    também não demonstra, por si só, a existência
    de uma execução infinita.
    """)
    return


@app.cell
def _(chcs_pos, predicado_next):

    # Contribuição LLM: função de ranking e CHCs de terminação.

    def ranking(cfa):

        if cfa["tipo"] != "Int":
            raise ValueError("O ranking utiliza Int.")

        return 2**(cfa["w"] // 2) - 1 - cfa["X"][1]


    def chcs_terminacao(cfa):

        X, X_next = cfa["X"], cfa["X_next"]
        rho = ranking(cfa)
        rho_next = predicado_next(cfa, rho)

        sistema = chcs_pos(cfa)
        Q = sistema["predicados"]
        clausulas = sistema["clausulas"].copy()

        del clausulas["error: segurança"]
        del clausulas["stop: correção"]

        contexto = z.And(
            Q["body"](*X),
            cfa["transicoes"]["body"]
        )

        clausulas.update({
            "Ranking: não negatividade em loop": z.ForAll(
                X,
                z.Implies(z.And(Q["loop"](*X), rho < 0), False)
            ),
            "Ranking: não negatividade após body": z.ForAll(
                X + X_next,
                z.Implies(z.And(contexto, rho_next < 0), False)
            ),
            "Ranking: decréscimo estrito": z.ForAll(
                X + X_next,
                z.Implies(z.And(contexto, rho_next >= rho), False)
            )
        })

        return {**sistema, "clausulas": clausulas}

    return (ranking, chcs_terminacao)


@app.cell
def _(
    chcs_terminacao,
    invariante_ciclo,
    spacer,
    validar_modelo
):

    # Contribuição LLM: prova automática ou por certificado explícito.

    def validar_terminacao(cfa, timeout=10000):

        inicio = perf_counter()
        sistema = chcs_terminacao(cfa)

        if len(sistema["clausulas"]) != 10 or len(sistema["predicados"]) != 5:
            raise ValueError("Estrutura incorreta das CHCs de terminação.")

        resolucao = spacer(sistema, timeout, procurar_ce=False)

        automatico = None
        explicito = None
        conclusao = "Inconclusiva"
        metodo = "—"

        if resolucao["estado"] == "sat":
            automatico = validar_modelo(
                sistema, resolucao["modelo"], timeout
            )

            if automatico["estado"] == "Validado":
                conclusao, metodo = "Demonstrada", "Spacer"

            elif automatico["estado"] == "Inválido":
                conclusao = "Certificado inválido — investigar"

        if (
            resolucao["estado"] in ("unknown", "erro")
            or (automatico and automatico["estado"] == "Inconclusivo")
        ):

            I = invariante_ciclo(cfa)
            sw = cfa["guardas"]

            certificado = {
                "system": cfa["estado_inicial"],
                "loop": I,
                "body": z.And(I, sw[("loop", "body")]),
                "stop": z.And(I, sw[("loop", "stop")]),
                "error": z.BoolVal(True)
            }

            explicito = validar_modelo(
                sistema, timeout=timeout, certificado=certificado
            )

            metodo = "Certificado explícito"

            if explicito["estado"] == "Validado":
                conclusao = "Demonstrada"

            elif explicito["estado"] == "Inválido":
                conclusao = "Certificado inválido — investigar"

        elif resolucao["estado"] == "unsat":
            conclusao = "Contradição a investigar"

        return {
            "w": cfa["w"],
            "B": cfa["B"],
            "sistema": sistema,
            "resolucao": resolucao,
            "automatico": automatico,
            "explicito": explicito,
            "conclusao": conclusao,
            "metodo": metodo,
            "tempo": perf_counter() - inicio
        }

    return (validar_terminacao,)


@app.cell
def _():

    botao_alinea4 = mo.ui.run_button(
        label="Executar provas de terminação"
    )

    botao_alinea4
    return (botao_alinea4,)


@app.cell
def _(
    botao_alinea4,
    criar_cfa,
    validar_terminacao,
    diagnostico_validacao
):

    mo.stop(not botao_alinea4.value)

    resultados_terminacao = [
        validar_terminacao(criar_cfa(w, 2**w, "Int"))
        for w in (2, 4, 6, 8, 10, 12)
    ]

    _linhas = []
    _obrigacoes = []
    _diagnosticos = []

    for _caso in resultados_terminacao:

        _w = _caso["w"]
        _res = _caso["resolucao"]
        _auto = _caso["automatico"]
        _exp = _caso["explicito"]

        _linhas.append({
            "w": _w,
            "B": _caso["B"],
            "CHCs": len(_caso["sistema"]["clausulas"]),
            "Spacer": _res["estado"],
            "Validação automática": _auto["estado"] if _auto else "—",
            "Certificado explícito": _exp["estado"] if _exp else "—",
            "Terminação": _caso["conclusao"],
            "Método": _caso["metodo"],
            "Máximo iterações": 2**(_w // 2) - 1,
            "Resolução (s)": _res["tempo"],
            "Total (s)": _caso["tempo"],
            "Motivo Spacer": _res["motivo"]
        })

        for _v in (_auto, _exp):

            if _v is None:
                continue

            _obrigacoes.extend([
                {"w": _w, "Certificado": _v["origem"], **r}
                for r in _v["clausulas"]
            ])

            if _v["estado"] != "Validado":
                _diagnosticos.append({
                    "w": _w,
                    "Certificado": _v["origem"],
                    "Modelo bruto": (
                        str(_res["modelo"])
                        if _v["origem"] == "Spacer" else "—"
                    ),
                    "Diagnóstico": diagnostico_validacao(_v)
                })

    mo.vstack([
        mo.md("### 4.3. Resultados da terminação"),
        mo.ui.table(_linhas, selection=None),

        mo.accordion({
            "Validação individual das CHCs":
                mo.ui.table(_obrigacoes, selection=None)
                if _obrigacoes else mo.md("Sem certificados."),

            "Diagnósticos":
                mo.ui.table(_diagnosticos, selection=None)
                if _diagnosticos else mo.md("Sem diagnósticos.")
        })
    ])

    return (resultados_terminacao,)


@app.cell
def _():
    mo.md(r"""
    ## 5. Resultados e conclusão

    ### Resultados anteriormente confirmados

    Na versão 0.3, os elementos do grupo confirmaram:

    - 5460 entradas analisadas exaustivamente;
    - 5214 execuções seguras e 246 com overflow;
    - Nenhuma falha na validação exaustiva;
    - Primeira entrada com overflow igual a B_max;
    - 48 obrigações indutivas confirmadas;
    - Seis traços de erro validados, com 3, 7, 15, 31,
      63 e 127 transições, respetivamente.

    Para w=2 e w=4, o Spacer devolveu sat no caso seguro
    e unsat no caso inseguro. A validação dos modelos
    sat ficou inconclusiva.

    Para w=6, 8, 10 e 12, devolveu unknown por timeout
    nos dois casos. A prova indutiva permitiu confirmar
    a segurança nas seis precisões.

    Estes resultados pertencem à versão 0.3, não à
    execução da versão atual.

    ### Conclusão matemática

    Para qualquer w positivo e par, deduzimos:

    $$
    B_{\max}(w)=(2^{w/2}-1)^2
    $$

    A segurança para $B\leq B_{\max}$, a correção parcial
    e a demonstração de terminação permitem estabelecer
    a correção total nessas condições:

    $$
    r=\lfloor\sqrt n\rfloor
    $$

    Para $B>B_{\max}$, continua a verificar-se a terminação,
    mas existem entradas que conduzem a overflow.

    A demonstração matemática é parametrizada por w.
    As verificações computacionais referem-se às
    precisões efetivamente analisadas.

    ### Revisão experimental pendente

    A versão 0.4.1 necessita de testes de regressão.
    A análise definitiva do desempenho e a investigação
    dos certificados inconclusivos serão realizadas
    após a execução desta versão.

    ## 6. Reprodutibilidade

    Executar o notebook através de:

    ```bash
    marimo edit raiz_quadrada.py
    ```

    Ou, utilizando as dependências declaradas no ficheiro:

    ```bash
    uv run marimo edit --sandbox raiz_quadrada.py
    ```

    Executar os botões das quatro alíneas e guardar
    os resultados, incluindo as versões do ambiente,
    tempos e diagnósticos do solver.

    As experiências de desempenho são independentes
    dos testes essenciais e possuem repetições opcionais.

    ## 7. Contribuição da LLM

    | Alínea | Contribuição |
    |---|---|
    | 1 | Formulação e construção do CFA, invariantes e verificações SMT. |
    | 2 | Formulação das CHCs, resolução, validação dos certificados e experimentação. |
    | 3 | Dedução do limite, prova indutiva, validação exaustiva e validação dos traços. |
    | 4 | Função de ranking, CHCs de terminação e certificado explícito. |
    | Revisão | Refatoração e consolidação da documentação. |

    As componentes elaboradas com a LLM estão identificadas
    nos comentários do código. As decisões de modelação
    foram discutidas com os elementos do grupo.

    Os elementos do grupo executaram e validaram as
    versões anteriores até à versão 0.3, tendo também
    atualizado os nomes das funções de validação do CFA.

    A versão atual aguarda execução e validação.

    A ligação para o diálogo será incluída no relatório final.
    """)
    return


if __name__ == "__main__":
    app.run()