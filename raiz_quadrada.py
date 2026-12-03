
# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

# TP3 — Exercício 2
# Versão 0.3 — CFA, CHCs e limite de segurança.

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

    Pretende-se verificar formalmente o seguinte programa:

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
    sendo $w$ par. O overflow na soma `s + t`
    constitui o estado de erro.

    Pretendemos verificar a correção parcial, a segurança
    relativamente ao overflow e a terminação, seguindo
    as metodologias dos Capítulos 3, 4 e 6.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## 1. Representação do CFA

    ### 1.1. Formulação matemática

    O vetor de estado e o seu clone são:

    $$
    X=(n,r,s,t),\qquad X'=(n',r',s',t')
    $$

    O limite da precisão original é $M=2^w-1$.

    Definimos o domínio original, a pré-condição e a
    pós-condição:

    $$
    D_w(X)\equiv\bigwedge_{v\in X}0\leq v\leq M
    $$

    $$
    A(X)\equiv 0\leq n\leq M\land n<B
    $$

    $$
    \Phi(X)\equiv r^2\leq n<(r+1)^2
    $$

    O CFA possui cinco locais: `system`, `loop`, `body`,
    `stop` e `error`.

    As ações não triviais são:

    $$
    F_{\mathrm{system}}(X)=(n,0,1,1)
    $$

    $$
    F_{\mathrm{body}}(X)=(n,r+1,s+t+2,t+2)
    $$

    Os restantes locais utilizam a identidade.

    A expressão $s+t+2$ respeita a ordem das atribuições,
    pois a atualização de $s$ utiliza o novo valor de $t$.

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
    A asserção final é verificada em `stop`,
    separadamente da ocorrência de overflow.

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

    O limite efetivo do programa continua a ser $M$.
    Todas as comparações BitVec são sem sinal.

    A pós-condição utiliza uma extensão para $2w+5$
    bits antes das somas e multiplicações, suficiente
    para representar os quadrados sem truncatura.

    Em Int, as operações são matematicamente exatas
    e os limites da precisão original são explícitos.
    """)
    return


@app.cell
def _():

    # Contribuição LLM: construção do CFA.
    # Semântica preservada relativamente à versão 0.1.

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

        estado_inicial = z.And(precondicao, dominio_original)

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
            "estado_inicial": estado_inicial,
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

    _linhas = [
        {
            "Origem": origem,
            "Ação": str(_cfa["atribuicoes"][origem]),
            "Destino": destino,
            "Guarda": str(guarda)
        }
        for (origem, destino), guarda in _cfa["guardas"].items()
    ]

    mo.vstack([
        mo.md(r"""
        ### 1.2. Representação do CFA

        Exemplo com $w=4$, $B=16$ e teoria Int.
        As ações seguem a ordem $(n,r,s,t)$.

        Os locais terminais `stop` e `error` não possuem
        ramos de saída. As suas ações são identidades.
        """),
        mo.ui.table(_linhas, selection=None)
    ])
    return


@app.cell
def _():
    mo.md(r"""
    ### 1.3. Invariante e fidelidade à precisão original

    Consideramos o seguinte candidato a invariante
    à entrada de `loop`:

    $$
    I(X)\equiv D_w(X)\land n<B
    \land t=2r+1
    \land s=(r+1)^2
    \land r^2\leq n
    $$

    **Inicialização.** A ação de `system` estabelece
    $r=0$, $s=1$ e $t=1$. A guarda garante uma entrada
    admissível. Logo, todas as condições de $I$ se verificam.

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
    mesmo quando a soma que atualiza $s$ causa overflow.

    Se $s'\leq M$, o invariante é preservado no regresso
    ao ciclo. Caso contrário, o CFA termina em `error`,
    conservando o resultado excessivo.

    Como `loop` utiliza a identidade, o domínio é também
    preservado nas transferências para `body` e `stop`.

    Inicialmente, $r,s,t$ são arbitrários dentro do domínio
    original e são substituídos pela ação de `system`.

    O invariante não faz parte das relações de transição.
    A sua validade é demonstrada por indução e verificada
    através das obrigações SMT seguintes.
    """)
    return


@app.cell
def _():

    # Contribuição LLM: invariante e operações simbólicas.

    def invariante_ciclo(cfa):

        n, r, s, t = cfa["X"]

        if cfa["tipo"] == "BitVec":
            n, r, s, t = [
                z.ZeroExt(v.size() + 1, v)
                for v in (n, r, s, t)
            ]
            le = z.ULE
        else:
            le = cfa["le"]

        return z.And(
            cfa["dominio_original"],
            cfa["precondicao"],
            t == 2 * r + 1,
            s == (r + 1) * (r + 1),
            le(r * r, n)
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

    return (
        invariante_ciclo,
        predicado_next,
        estado_concreto
    )


@app.cell
def _():

    # Contribuição LLM: mecanismo comum de validação SMT.

    def verificar_smt(nome, formula, esperado=z.unsat, timeout=10000):

        solver = z.Solver()
        solver.set(timeout=timeout)
        solver.add(formula)

        resultado = solver.check()

        if resultado == esperado:
            estado, detalhe = "OK", ""

        elif resultado == z.unknown:
            estado, detalhe = "Inconclusivo", solver.reason_unknown()

        else:
            estado = "FALHOU"
            detalhe = str(solver.model()) if resultado == z.sat else ""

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

    # Contribuição LLM: testes de regressão da alínea 1.
    # Nome atualizado pelos elementos do grupo.

    def validar_cfa(tipo, timeout=5000):

        cfa = criar_cfa(4, 16, tipo)

        X, X_next = cfa["X"], cfa["X_next"]
        n, r, s, t = X
        T, sw = cfa["transicoes"], cfa["guardas"]

        testes = []

        casos = [
            ("system", (8, 3, 7, 9), (8, 0, 1, 1), "loop"),
            ("loop", (8, 1, 4, 3), (8, 1, 4, 3), "body"),
            ("body", (8, 1, 4, 3), (8, 2, 9, 5), "loop"),
            ("loop", (8, 2, 9, 5), (8, 2, 9, 5), "stop"),
            ("body", (9, 2, 9, 5), (9, 3, 16, 7), "error")
        ]

        # Existência e correção de cada transição concreta.
        for origem, entrada, saida, destino in casos:

            nome = f"{origem} -> {destino}"
            contexto = z.And(
                estado_concreto(X, entrada),
                T[origem]
            )

            objetivo = z.And(
                estado_concreto(X_next, saida),
                predicado_next(cfa, sw[(origem, destino)])
            )

            testes.append((
                f"{nome}: existência",
                z.And(contexto, objetivo),
                z.sat
            ))

            testes.append((
                f"{nome}: resultado e guarda",
                z.And(contexto, z.Not(objetivo)),
                z.unsat
            ))

        # Guardas mutuamente exclusivas e complementares.
        for origem, a, b in (
            ("loop", "body", "stop"),
            ("body", "loop", "error")
        ):
            testes.append((
                f"Guardas complementares: {origem}",
                z.Not(z.Xor(sw[(origem, a)], sw[(origem, b)])),
                z.unsat
            ))

        # Restrições da entrada.
        restrito = criar_cfa(4, 9, tipo)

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
            )
        ])

        # Coerência do wp para um predicado arbitrário.
        Q = z.Function(
            f"Q_teste_{tipo}",
            *([cfa["sort"]] * len(X)),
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

        # Asserção final sem truncatura.
        Phi = cfa["postcondicao"]

        testes.extend([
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

        return [
            {
                "Tipo": tipo, "w": 4,
                **verificar_smt(nome, formula, esperado, timeout)
            }
            for nome, formula, esperado in testes
        ]

    return (validar_cfa,)


@app.cell
def _(
    criar_cfa,
    invariante_ciclo,
    predicado_next,
    verificar_smt
):

    # Contribuição LLM: validação das obrigações indutivas.
    # v0.3: parâmetro B opcional, para reutilização na alínea 3.

    def validar_invariante(w, tipo, timeout=10000, B=None):

        cfa = criar_cfa(
            w, 2**w if B is None else B, tipo
        )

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
            "Preservação em iteração normal": z.And(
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

    return (validar_invariante,)


@app.cell
def _():
    mo.md(r"""
    ### 1.4. Validação do CFA

    Para verificar uma implicação $P\Rightarrow Q$,
    testamos a satisfatibilidade de $P\land\neg Q$.

    O resultado `unsat` confirma a validade da implicação.
    O resultado `sat` identifica um contraexemplo.
    O resultado `unknown` é inconclusivo.

    Verificamos as transições concretas, as guardas,
    a coerência do wp, as obrigações indutivas e a
    ausência de truncatura indevida.

    Os testes de existência das transições evitam
    validações trivialmente verdadeiras devido a
    antecedentes impossíveis.
    """)
    return


@app.cell
def _():

    botao_regressao = mo.ui.run_button(
        label="Executar testes de regressão da alínea 1"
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
        mo.md(f"**Testes bem-sucedidos: {_ok}/{len(resultados_alinea1)}**"),
        mo.ui.table(resultados_alinea1, selection=None)
    ])

    return (resultados_alinea1,)


@app.cell
def _():
    mo.md(r"""
    ## 2. Sistemas de CHCs

    ### 2.1. Formulação matemática

    Seguindo a metodologia do Capítulo 4, associamos
    um predicado desconhecido a cada local do CFA.

    Utilizamos a notação do enunciado, que troca as
    letras P e Q relativamente aos materiais teóricos.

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

    Utilizamos o wp do destino porque o predicado
    $P_b$ se refere ao estado após a ação de $b$.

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

    A equivalência é decomposta em duas cláusulas.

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

    Utilizamos a transição da origem e avaliamos a
    guarda sobre os dados produzidos.

    Esta relação corresponde à utilização do
    strongest post-condition, sem necessitar de
    implementar explicitamente esse transformador.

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

    Utilizamos implicações indutivas suficientes para
    verificar segurança e correção parcial, mantendo
    as equivalências nas condições de fronteira.

    O invariante da primeira alínea não é fornecido
    ao Spacer.
    """)
    return


@app.cell
def _(predicado_next):

    # Contribuição LLM: geração das CHCs a partir do CFA.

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
    ### 2.2. Resolução com Spacer

    Utilizamos `SolverFor("HORN")`.

    - `sat`: existe uma interpretação dos predicados
      que satisfaz todas as CHCs;
    - `unsat`: não existe uma interpretação que satisfaça
      as obrigações de segurança e correção;
    - `unknown`: a resolução é inconclusiva.

    Um modelo encontrado será validado através de
    consultas SMT independentes.

    Nos casos `unsat`, procuramos um contraexemplo
    concreto entre um número limitado de entradas.
    Esta pesquisa não constitui uma determinação
    de $B_{\max}$.

    Nenhum dos sistemas demonstra a terminação.
    """)
    return


@app.cell
def _():

    # Contribuição LLM: execução concreta do programa.
    # Reutilizada na validação exaustiva da alínea 3.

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

    # Contribuição LLM: resolução das CHCs com Spacer.

    def spacer(chcs, timeout=10000):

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

            elif estado == z.unsat:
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
def _():
    mo.md(r"""
    ### 2.3. Validação independente dos modelos

    Seja $\mathcal M$ o modelo devolvido pelo Spacer
    e $C_i$ uma cláusula.

    Para cada cláusula verificamos:

    $$
    SAT(\neg C_i[\mathcal M])=unsat
    $$

    Extraímos as interpretações dos predicados utilizando
    argumentos simbólicos novos. Abrimos a quantificação
    universal das cláusulas e substituímos as aplicações
    dos predicados pelas expressões correspondentes.

    A substituição respeita os argumentos efetivos de
    cada aplicação.

    Por exemplo, se $P(a,b,c,d)=a\geq b$, então:

    $$
    P(n,r+1,s+t+2,t+2)\equiv n\geq r+1
    $$

    Não utilizamos model completion, nem permitimos
    predicados desconhecidos residuais na fórmula
    submetida ao solver.

    O certificado é validado apenas quando todas
    as cláusulas forem confirmadas como válidas.

    Uma interpretação que não consiga ser expandida
    pela implementação, ou uma consulta `unknown`,
    origina uma validação inconclusiva.
    """)
    return


@app.cell
def _(verificar_smt):

    # Contribuição LLM:
    # expansão das interpretações e validação independente.

    def simbolos_validos(expr, permitidos):

        if not z.is_app(expr):
            return False

        if expr.decl().kind() == z.Z3_OP_UNINTERPRETED:
            return any(z.eq(expr, v) for v in permitidos)

        return all(
            simbolos_validos(filho, permitidos)
            for filho in expr.children()
        )


    def validar_modelo(chcs, modelo, timeout=10000):

        inicio = perf_counter()
        interpretacoes = {}
        assercoes = {}
        erros = {}
        resultados = []

        X = chcs["cfa"]["X"]

        # 1. Extrair cada interpretação com argumentos arbitrários.
        for local, predicado in chcs["predicados"].items():

            args = tuple(
                z.FreshConst(predicado.domain(i))
                for i in range(predicado.arity())
            )

            try:
                expr = z.simplify(
                    modelo.eval(predicado(*args), model_completion=False)
                )

                if not simbolos_validos(expr, args):
                    raise ValueError("Interpretação incompleta.")

                interpretacoes[predicado] = (args, expr)
                assercoes[local] = z.substitute(expr, *zip(args, X))

            except (z.Z3Exception, ValueError, AttributeError) as erro:
                erros[local] = str(erro)

        # 2. Substituir as aplicações dos predicados numa fórmula.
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

        # 3. Validar cada cláusula separadamente.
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
            "assercoes": assercoes,
            "clausulas": resultados,
            "erros_extracao": erros,
            "tempo": perf_counter() - inicio
        }

    return (validar_modelo,)


@app.cell
def _(
    criar_cfa,
    chcs_pre,
    chcs_pos,
    spacer,
    validar_modelo
):

    # Contribuição LLM:
    # execução de uma configuração, comum aos testes
    # e às experiências de desempenho.

    def executar_caso(w, B, tipo, orientacao, timeout=10000):

        cfa = criar_cfa(w, B, tipo)

        geradores = {"Pré": chcs_pre, "Pós": chcs_pos}
        inicio = perf_counter()
        sistema = geradores[orientacao](cfa)
        tempo_geracao = perf_counter() - inicio

        resolucao = spacer(sistema, timeout)
        validacao = None

        if resolucao["modelo"] is not None:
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
            "Geração (s)": round(caso["tempo_geracao"], 6),
            "Resolução (s)": round(r["tempo"], 6) if r["tempo"] is not None else None,
            "Validação (s)": round(v["tempo"], 6) if v else None,
            "Timeout (ms)": r["timeout_ms"],
            "Contraexemplo n": ce["n"] if ce else None,
            "Motivo": r["motivo"]
        }

    return (executar_caso, linha_resultado)


@app.cell
def _():
    mo.md(r"""
    ### 2.4. Testes essenciais

    Consideramos duas configurações de pequena dimensão:

    | w | B | Resultado esperado |
    |---|---|---|
    | 4 | 4 | sat |
    | 4 | 16 | unsat |

    A segunda admite a entrada $n=9$, cuja execução
    provoca overflow na soma $9+7=16$.

    Testamos ambas as teorias e orientações, verificando
    a estrutura das CHCs, o resultado do Spacer e a
    validação independente dos modelos obtidos.

    Estes resultados esperados não constituem medições.
    """)
    return


@app.cell
def _():

    botao_testes_alinea2 = mo.ui.run_button(
        label="Executar testes essenciais da alínea 2"
    )

    botao_testes_alinea2
    return (botao_testes_alinea2,)


@app.cell
def _(
    botao_testes_alinea2,
    executar_caso,
    linha_resultado
):

    mo.stop(not botao_testes_alinea2.value)

    casos_essenciais = [
        executar_caso(4, B, tipo, orientacao)
        for B in (4, 16)
        for tipo in ("BitVec", "Int")
        for orientacao in ("Pré", "Pós")
    ]

    _linhas = []

    for _caso in casos_essenciais:

        _linha = linha_resultado(_caso)
        _esperado = "sat" if _caso["B"] == 4 else "unsat"

        _estrutura = (
            len(_caso["sistema"]["clausulas"]) == 9
            and len(_caso["sistema"]["predicados"]) == 5
        )

        if not _estrutura or _linha["Estado"] == "erro":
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
            _teste = (
                "OK" if _linha["Contraexemplo n"] is not None
                else "Inconclusivo"
            )

        _linhas.append({
            **_linha,
            "Esperado": _esperado,
            "Teste": _teste
        })

    mo.ui.table(_linhas, selection=None)
    return (casos_essenciais,)


@app.cell
def _(casos_essenciais):

    # Contribuição LLM: apresentação dos certificados e traços.

    _assercoes = []
    _validacoes = []
    _tracos = []

    for _caso in casos_essenciais:

        _id = (
            f"B={_caso['B']} | {_caso['tipo']} | {_caso['orientacao']}"
        )

        _v = _caso["validacao"]
        _ce = _caso["resolucao"]["contraexemplo"]

        if _v:
            _assercoes.extend([
                {"Caso": _id, "Local": local, "Asserção": str(expr)}
                for local, expr in _v["assercoes"].items()
            ])

            _validacoes.extend([
                {"Caso": _id, **resultado}
                for resultado in _v["clausulas"]
            ])

            _validacoes.extend([
                {
                    "Caso": _id,
                    "Teste": f"Extração: {local}",
                    "Estado": "Inconclusivo",
                    "Detalhe": erro
                }
                for local, erro in _v["erros_extracao"].items()
            ])

        if _ce:
            _tracos.extend([
                {
                    "Caso": _id,
                    "Passo": i,
                    "Local": local,
                    "n": n, "r": r, "s": s, "t": t
                }
                for i, (local, n, r, s, t) in enumerate(_ce["traco"])
            ])

    mo.vstack([
        mo.md("#### Asserções encontradas"),
        mo.ui.table(_assercoes, selection=None) if _assercoes
        else mo.md("Sem asserções disponíveis."),

        mo.md("#### Validação independente das CHCs"),
        mo.ui.table(_validacoes, selection=None) if _validacoes
        else mo.md("Sem modelos para validar."),

        mo.md("#### Contraexemplos por execução concreta"),
        mo.ui.table(_tracos, selection=None) if _tracos
        else mo.md("Sem contraexemplos disponíveis."),

        mo.md("A validação formal dos traços é realizada na alínea 3.")
    ])

    return


@app.cell
def _():
    mo.md(r"""
    ### 2.5. Experiências de desempenho

    Consideramos as precisões:

    $$
    w\in\{2,4,6,8\}
    $$

    Para cada precisão, utilizamos os limites:

    $$
    B\in\{2^{w-2},2^w\}
    $$

    Estes valores são escolhas experimentais,
    não correspondendo à determinação de $B_{\max}$.

    Comparamos BitVec e Int nas duas orientações,
    utilizando um timeout de 10 segundos por consulta
    ao Spacer e por validação individual de uma CHC.

    O tempo de resolução mede apenas `solver.check()`.
    A geração das cláusulas e a validação são medidas
    separadamente.

    Cada consulta utiliza um solver novo, com os
    restantes parâmetros por omissão.

    A exploração inicial contém 32 configurações.
    Quando são pedidas três repetições, estas são
    realizadas apenas nas configurações decididas
    durante a exploração inicial.

    A mediana é calculada quando as três repetições
    concordam com o resultado inicial.

    Em BitVec, o aumento da precisão pode dificultar
    as operações sobre vetores de bits. Em Int,
    a pós-condição contém aritmética não linear.

    Registamos os resultados `unknown` e as suas
    razões, sem interpretar um timeout como uma
    impossibilidade de resolução.
    """)
    return


@app.cell
def _():

    mo.md(
        f"""
        #### Ambiente experimental

        - Python: {platform.python_version()}
        - Marimo: {version("marimo")}
        - Z3: {z.get_full_version()}
        - Sistema: {platform.platform()}
        - Processador: {platform.processor() or "Não identificado"}
        - Arquitetura: {platform.machine()}
        - Timeout: 10000 ms
        """
    )
    return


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
    executar_caso,
    linha_resultado,
    repetir_experiencias,
    botao_experiencias
):

    # Contribuição LLM:
    # exploração experimental e repetições opcionais.

    mo.stop(not botao_experiencias.value)

    resultados_desempenho = []

    for _w in (2, 4, 6, 8):
        for _B in (2**(_w - 2), 2**_w):
            for _tipo in ("BitVec", "Int"):
                for _orientacao in ("Pré", "Pós"):

                    _caso = executar_caso(
                        _w, _B, _tipo, _orientacao
                    )

                    _linha = linha_resultado(_caso)
                    _linha["Repetições"] = 0
                    _linha["Estados das repetições"] = ""
                    _linha["Tempos das repetições (s)"] = ""
                    _linha["Mediana (s)"] = None
                    _linha["Validação das repetições"] = ""
                    _linha["Diagnósticos das repetições"] = ""

                    if (
                        repetir_experiencias.value
                        and _linha["Estado"] in ("sat", "unsat")
                    ):

                        _reps = [
                            linha_resultado(executar_caso(
                                _w, _B, _tipo, _orientacao
                            ))
                            for _ in range(3)
                        ]

                        _estados = [r["Estado"] for r in _reps]
                        _tempos = [r["Resolução (s)"] for r in _reps]

                        _linha["Repetições"] = len(_reps)
                        _linha["Estados das repetições"] = str(_estados)
                        _linha["Tempos das repetições (s)"] = str(_tempos)

                        _linha["Validação das repetições"] = str([
                            r["Validação"] for r in _reps
                        ])

                        _linha["Diagnósticos das repetições"] = "; ".join(
                            f"{i + 1}: {r['Motivo']}"
                            for i, r in enumerate(_reps)
                            if r["Motivo"]
                        )

                        if (
                            all(e == _linha["Estado"] for e in _estados)
                            and all(t is not None for t in _tempos)
                        ):
                            _linha["Mediana (s)"] = median(_tempos)

                    resultados_desempenho.append(_linha)

    mo.ui.table(resultados_desempenho, selection=None)
    return (resultados_desempenho,)


@app.cell
def _():
    mo.md(r"""
    ### 2.6. Análise dos resultados

    A análise deve distinguir os estados do Spacer,
    a validação independente dos certificados e
    os limites computacionais observados.

    Não foi fornecido ao Spacer o invariante matemático
    da primeira alínea, nem foi simplificada a
    pós-condição original.

    As conclusões experimentais devem basear-se nas
    medições efetivamente obtidas.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## 3. Limite máximo de segurança

    ### 3.1. Dedução de B_max

    Seja $k=2^{w/2}$. Como $w$ é par:

    $$
    M=2^w-1=k^2-1
    $$

    Pelo invariante da primeira alínea, a variável $s$
    percorre os quadrados perfeitos, satisfazendo:

    $$
    s=(r+1)^2
    $$

    O maior quadrado perfeito representável é $(k-1)^2$.
    O quadrado seguinte, $k^2$, excede $M$.

    Como o corpo é executado quando $s\leq n$,
    a primeira entrada que provoca overflow é:

    $$
    n_{\mathrm{overflow}}=(k-1)^2
    $$

    A pré-condição utiliza um limite exclusivo $n<B$.
    Assim:

    $$
    \boxed{B_{\max}(w)=(2^{w/2}-1)^2}
    $$

    A maior entrada individual segura é $B_{\max}(w)-1$.

    #### Segurança para B = B_max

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

    Portanto, a guarda do ramo para `error` é falsa.

    #### Insegurança para B = B_max + 1

    A entrada $n=(k-1)^2$ passa a ser admissível.

    O programa alcança, sem overflow, o estado:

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
    demonstrando a maximalidade do limite obtido.
    """)
    return


@app.cell
def _(executar_programa):

    # Contribuição LLM:
    # fórmula do limite e validação exaustiva das entradas.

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

            # Qualquer execução sem overflow deve produzir
            # a raiz quadrada inteira correta.
            if estado != "overflow":
                if estado != "stop" or r != isqrt(n):
                    falhas.append((n, "Resultado incorreto"))

            # Confirmar toda a fronteira de segurança.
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
                "OK"
                if not falhas and primeiro_overflow == limite
                else "FALHOU"
            ),
            "Tempo (s)": round(perf_counter() - inicio, 6)
        }

    return (B_max, validar_exaustivamente)


@app.cell
def _():
    mo.md(r"""
    ### 3.2. Verificação formal do limite

    Reutilizamos as CHCs da segunda alínea com
    $B=B_{\max}$ e $B=B_{\max}+1$.

    Esperamos, respetivamente, `sat` e `unsat`.

    A configuração inicial escolhida é BitVec com
    orientação às pós-condições, evitando a aritmética
    inteira não linear. Esta escolha é provisória até
    ser confrontada com as medições da segunda alínea.

    Quando o caso seguro não dispõe de um certificado
    validado pelo Spacer, recorremos à verificação de
    invariantes do Capítulo 4.

    Além da inicialização e preservação do invariante
    $I_B$, verificamos a insatisfatibilidade de:

    $$
    I_B(X)\land s\leq n\land T_{\mathrm{body}}(X,X')
    \land sw_{\mathrm{body,error}}(X')
    $$

    Esta fórmula representa uma iteração que parte de
    um estado abrangido pelo invariante e provoca overflow.

    Verificamos também a correção parcial:

    $$
    I_B(X)\land s>n\land\neg\Phi(X)
    $$

    Se todas as obrigações forem válidas, obtemos uma
    prova indutiva de segurança e correção parcial.

    No caso inseguro, executamos diretamente a entrada
    crítica $n=B_{\max}(w)$ e validamos o traço.

    Para cada passo $(a,X_i)\rightarrow(b,X_{i+1})$:

    $$
    X=X_i\land X'=X_{i+1}\land
    T_a(X,X')\land sw_{a,b}(X')
    $$

    A consulta deve ser satisfazível.

    Verificamos ainda o estado inicial, a existência
    dos ramos, a representabilidade dos valores concretos
    e a chegada ao local `error`.

    Um traço válido até `error` contradiz as cláusulas
    de segurança, demonstrando que o sistema de CHCs
    não pode ter modelo, mesmo que o Spacer devolva
    `unknown`.

    Distinguimos sempre o resultado computacional do
    Spacer da prova alternativa obtida.
    """)
    return


@app.cell
def _(
    estado_concreto,
    predicado_next,
    verificar_smt,
    invariante_ciclo,
    validar_invariante
):

    # Contribuição LLM:
    # validação formal do contraexemplo e prova indutiva.

    def validar_traco(cfa, traco, timeout=10000):

        if not traco or traco[0][0] != "system":
            return "Inválido", "Local inicial incorreto."

        if traco[-1][0] != "error":
            return "Inválido", "O traço não termina em error."

        X, X_next = cfa["X"], cfa["X_next"]
        T, sw = cfa["transicoes"], cfa["guardas"]

        # Validar os valores antes de qualquer conversão
        # para expressões simbólicas.
        for i, estado in enumerate(traco):

            local, *valores = estado

            if local not in cfa["locais"] or len(valores) != len(X):
                return "Inválido", f"Estado mal formado no passo {i}."

            for variavel, valor in zip(X, valores):

                if type(valor) is not int or valor < 0:
                    return "Inválido", f"Valor inválido no passo {i}."

                if z.is_bv(variavel) and valor >= 2**variavel.size():
                    return "Inválido", f"Truncatura no passo {i}."

            # Os locais não associados ao erro devem respeitar
            # a precisão original. Em error, apenas s pode exceder M.
            for j, valor in enumerate(valores):
                if valor > cfa["M"] and not (local == "error" and j == 2):
                    return "Inválido", f"Domínio original violado no passo {i}."

        inicial = verificar_smt(
            "Estado inicial do traço",
            z.And(
                cfa["estado_inicial"],
                estado_concreto(X, traco[0][1:])
            ),
            z.sat,
            timeout
        )

        resultados = [inicial]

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

        if any(r["Estado"] == "FALHOU" for r in resultados):
            return "Inválido", str([
                r for r in resultados if r["Estado"] == "FALHOU"
            ])

        if any(r["Estado"] != "OK" for r in resultados):
            return "Inconclusivo", str([
                r for r in resultados if r["Estado"] != "OK"
            ])

        return "Validado", f"{len(traco) - 1} transições verificadas."


    def provar_seguranca_indutiva(cfa, timeout=10000):

        resultados = validar_invariante(
            cfa["w"], cfa["tipo"], timeout, B=cfa["B"]
        )

        I = invariante_ciclo(cfa)
        sw = cfa["guardas"]

        resultados.append(verificar_smt(
            "Inacessibilidade de error",
            z.And(
                I,
                sw[("loop", "body")],
                cfa["transicoes"]["body"],
                predicado_next(cfa, sw[("body", "error")])
            ),
            z.unsat,
            timeout
        ))

        resultados.append(verificar_smt(
            "Correção parcial em stop",
            z.And(
                I,
                sw[("loop", "stop")],
                z.Not(cfa["postcondicao"])
            ),
            z.unsat,
            timeout
        ))

        return resultados

    return (provar_seguranca_indutiva, validar_traco)


@app.cell
def _():

    botao_alinea3 = mo.ui.run_button(
        label="Executar provas e validações da alínea 3"
    )

    botao_alinea3
    return (botao_alinea3,)


@app.cell
def _(
    B_max,
    botao_alinea3,
    executar_caso,
    executar_programa,
    provar_seguranca_indutiva,
    validar_exaustivamente,
    validar_traco
):

    # Contribuição LLM:
    # execução das provas e validações da terceira alínea.

    mo.stop(not botao_alinea3.value)

    _tipo, _orientacao = "BitVec", "Pós"
    _timeout = 10000

    resultados_exaustivos = []
    resultados_seguranca = []
    obrigacoes_alinea3 = []
    tracos_alinea3 = []

    for _w in (2, 4, 6, 8, 10, 12):

        _B = B_max(_w)

        resultados_exaustivos.append(
            validar_exaustivamente(_w)
        )

        for _limite in (_B, _B + 1):

            _inicio = perf_counter()

            _caso = executar_caso(
                _w, _limite, _tipo, _orientacao, _timeout
            )

            _cfa = _caso["sistema"]["cfa"]
            _res = _caso["resolucao"]
            _val = _caso["validacao"]

            _esperado = "sat" if _limite == _B else "unsat"
            _prova = "Inconclusiva"
            _metodo = "—"
            _detalhe = ""

            # Caso seguro: certificado CHC ou indução.
            if _limite == _B:

                if _res["estado"] == "sat" and _val and _val["estado"] == "Validado":

                    _prova = "Seguro"
                    _metodo = "CHCs"

                elif _res["estado"] != "unsat":

                    _obrigacoes = provar_seguranca_indutiva(
                        _cfa, _timeout
                    )

                    obrigacoes_alinea3.extend([
                        {"w": _w, "B": _limite, **r}
                        for r in _obrigacoes
                    ])

                    _metodo = "Indução"

                    if all(r["Estado"] == "OK" for r in _obrigacoes):
                        _prova = "Seguro"
                    else:
                        _detalhe = "Nem todas as obrigações foram demonstradas."

                else:
                    _prova = "Contradição a investigar"
                    _detalhe = "Spacer devolveu unsat no caso teoricamente seguro."

            # Caso inseguro: entrada crítica conhecida.
            else:

                _estado, _, _traco = executar_programa(_B, _w)

                _estado_traco, _detalhe = validar_traco(
                    _cfa, _traco, _timeout
                )

                _metodo = "Traço concreto"

                if _estado == "overflow" and _estado_traco == "Validado":
                    _prova = "Inseguro"

                if _res["estado"] == "sat" and _prova == "Inseguro":
                    _prova = "Contradição a investigar"

                tracos_alinea3.append({
                    "w": _w,
                    "B": _limite,
                    "n": _B,
                    "Validação": _estado_traco,
                    "Traço": _traco,
                    "Detalhe": _detalhe
                })

            resultados_seguranca.append({
                "w": _w,
                "B": _limite,
                "Esperado": _esperado,
                "Spacer": _res["estado"],
                "Modelo": _val["estado"] if _val else "—",
                "Conclusão": _prova,
                "Método": _metodo,
                "Resolução (s)": (
                    round(_res["tempo"], 6)
                    if _res["tempo"] is not None else None
                ),
                "Total (s)": round(perf_counter() - _inicio, 6),
                "Motivo Spacer": _res["motivo"],
                "Detalhe": _detalhe
            })

    mo.vstack([
        mo.md("### 3.3. Validação exaustiva"),
        mo.ui.table(resultados_exaustivos, selection=None),

        mo.md("### 3.4. Provas do limite de segurança"),
        mo.ui.table(resultados_seguranca, selection=None),

        mo.md("#### Obrigações da prova indutiva"),
        mo.ui.table(obrigacoes_alinea3, selection=None)
        if obrigacoes_alinea3
        else mo.md("Não foi necessário recorrer à indução."),

        mo.md("#### Validação dos traços de erro"),
        mo.ui.table([
            {
                "w": item["w"],
                "B": item["B"],
                "n": item["n"],
                "Passos": len(item["Traço"]) - 1,
                "Validação": item["Validação"],
                "Detalhe": item["Detalhe"]
            }
            for item in tracos_alinea3
        ], selection=None),

        mo.md("#### Exemplo de contraexemplo para w = 4"),
        mo.ui.table([
            {
                "Passo": i,
                "Local": local,
                "n": n, "r": r, "s": s, "t": t
            }
            for item in tracos_alinea3
            if item["w"] == 4
            for i, (local, n, r, s, t) in enumerate(item["Traço"])
        ], selection=None)
    ])

    return (
        resultados_exaustivos,
        resultados_seguranca,
        obrigacoes_alinea3,
        tracos_alinea3
    )


@app.cell
def _():
    mo.md(r"""
    ### 3.5. Análise dos resultados

    A fórmula deduzida estabelece o limite exclusivo
    de segurança para qualquer w positivo e par.

    A validação exaustiva permite confrontar essa
    dedução com todas as entradas das precisões testadas.

    As provas por CHCs ou por indução verificam a
    segurança do CFA. Os traços concretos validados
    demonstram a insegurança para B_max + 1.

    Um resultado `unknown` do Spacer não é alterado
    para `sat` ou `unsat` quando uma propriedade é
    demonstrada através de outra metodologia.

    Os resultados computacionais devem ser analisados
    após a execução desta alínea.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## Validação pendente

    Resta demonstrar a terminação do programa, conforme
    a quarta alínea do enunciado.

    ## Contribuição da LLM

    | Alínea | Contribuição |
    |---|---|
    | 1 | Formulação e construção do CFA, invariantes e testes SMT. |
    | 2 | Formulação das CHCs, Spacer, validação dos modelos e experimentação. |
    | 3 | Dedução do limite de segurança, validação exaustiva, prova indutiva e validação dos traços. |

    As componentes de código elaboradas com a LLM
    estão identificadas por comentários.

    As decisões de modelação foram discutidas com
    os elementos do grupo.

    As versões anteriores foram executadas pelo grupo,
    que confirmou o seu funcionamento.

    Os elementos do grupo alteraram os nomes das funções
    testar_cfa e testar_invariante para validar_cfa e
    validar_invariante, respetivamente.

    A versão 0.3 deverá ser validada através dos testes
    de regressão e das novas verificações da alínea 3.

    A ligação para o diálogo será incluída no relatório.

    ## Histórico de versões

    | Versão | Alterações |
    |---|---|
    | 0.1 | CFA e validação. |
    | 0.2 | CHCs, Spacer e experiências. |
    | 0.2.1 | Simplificação da infraestrutura e apresentação. |
    | 0.3 | Limite de segurança, validação exaustiva, indução e validação formal de contraexemplos. |
    """)
    return


if __name__ == "__main__":
    app.run()
