# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

# TP3 — Exercício 2
# Versão 1.0 final — Consolidação académica (contribuição LLM)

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
    from html import escape
    import csv
    import io


@app.cell
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 2: raiz quadrada inteira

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

    As variáveis são inteiros sem sinal de $w$ bits, com $w$ positivo e par.
    O overflow em `s+t` conduz a `error`. Verificamos o CFA, a correção
    parcial e segurança, o limite de entrada e a terminação (Capítulos 3, 4 e 6).

    ## 1. CFA e invariante

    Sejam $X=(n,r,s,t)$, o clone $X'$ e $M=2^w-1$.

    $$
    D_w(X)=\bigwedge_{v\in X}0\le v\le M,\quad
    A(X)=0\le n\le M\land n<B
    $$
    $$
    Init=A\land D_w,\qquad \Phi=r^2\le n<(r+1)^2
    $$

    Os valores iniciais de $r,s,t$ são arbitrários no domínio original.
    As ações de `system` e `body` são, respetivamente,
    $F_{system}(X)=(n,0,1,1)$ e $F_{body}(X)=(n,r+1,s+t+2,t+2)$.
    As restantes são identidades. A soma usa o novo valor de $t$.

    $$
    T_\ell(X,X')\equiv X'=F_\ell(X),\qquad wp_\ell(Q)=Q(F_\ell(X))
    $$

    Cada ramo é $T_a(X,X')\land sw_{a,b}(X')$: a guarda é avaliada
    após a ação de origem. `stop` e `error` são terminais distintos.

    **Precisão.** Com operandos no domínio original, $r+1\le2^w$,
    $t+2\le2^w+1$ e $s+t+2\le2^{w+1}$. Portanto, $w+2$ bits
    permitem detetar overflow sem truncatura; o limite efetivo permanece $M$.
    Usamos comparações unsigned e estendemos a largura para $2w+5$ antes
    de calcular os quadrados da asserção. Em Int as somas são exatas.

    **Invariante do ciclo:**
    $$
    I=D_w\land A\land t=2r+1\land s=(r+1)^2\land r^2\le n
    $$

    A inicialização estabelece $I$ com $(r,s,t)=(0,1,1)$.
    Se $I\land s\le n$, então $r'=r+1$, $t'=t+2=2r'+1$,
    $s'=s+t+2=(r'+1)^2$ e $(r')^2=s\le n$.
    Com $k=2^{w/2}$, resulta $r'\le k-1\le M$ e
    $t'\le2k-1\le M$ (pois $k\ge2$).
    Se $s'\le M$, preservamos $I$; senão, chegamos a `error`.
    A identidade preserva $I$ nos ramos de `loop`.
    Assim, Int e BitVec alargado representam a mesma execução acessível.
    O invariante não restringe artificialmente as transições.
    Em `stop`, $I\land s>n$ implica $\Phi$.

    Para validar $P\Rightarrow Q$, verificamos $P\land\neg Q$:
    `unsat` confirma a validade, `sat` refuta e `unknown` é inconclusivo.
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
def _(criar_cfa, estado_concreto, invariante_ciclo, predicado_next, verificar_smt):
    # Contribuição LLM: regressão estrutural e indutiva (77 consultas).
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
        for a, entrada, saida, b in casos:
            contexto = z.And(estado_concreto(X, entrada), T[a])
            objetivo = z.And(estado_concreto(X_next, saida),
                             predicado_next(cfa, sw[(a, b)]))
            nome = f"{a} -> {b}"
            testes.append((nome + ": existência", z.And(contexto, objetivo), z.sat))
            testes.append((nome + ": resultado e guarda",
                           z.And(contexto, z.Not(objetivo)), z.unsat))

        for a, b, c in (("loop", "body", "stop"), ("body", "loop", "error")):
            testes.append((f"Guardas complementares: {a}",
                           z.Not(z.Xor(sw[(a, b)], sw[(a, c)])), z.unsat))

        restrito = criar_cfa(4, 9, tipo)
        A, Phi = cfa["precondicao"], cfa["postcondicao"]
        testes.extend([
            ("Exclusão de n = B", z.And(restrito["X"][0] == 9,
                                      restrito["precondicao"]), z.unsat),
            ("Exclusão de n > M", z.And(n == 16, A), z.unsat),
            ("Admissão de n = M", z.And(n == 15, A), z.sat),
            ("Pós-condição válida", z.And(n == 15, r == 3, z.Not(Phi)), z.unsat),
            ("Pós-condição inválida", z.And(n == 15, r == 2, Phi), z.unsat)
        ])
        # Predicado arbitrário para testar a equivalência entre wp e T.
        Q = z.Function(f"Q_teste_{tipo}", *([cfa["sort"]] * 4), z.BoolSort())
        for local in cfa["locais"]:
            diferenca = z.Xor(cfa["wp"](local, Q(*X)), Q(*X_next))
            testes.append((f"Coerência wp: {local}", z.And(T[local], diferenca), z.unsat))
        return [
            {"Tipo": tipo, "w": 4, **verificar_smt(nome, formula, esperado, timeout)}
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
        limites = z.And(le(constante(0), rp), le(rp, constante(M)),
                        le(constante(0), tp), le(tp, constante(M)))
        obrigacoes = {
            "Inicialização do invariante": z.And(
                cfa["estado_inicial"], T["system"],
                predicado_next(cfa, sw[("system", "loop")]), z.Not(Ip)),
            "Preservação após iteração normal": z.And(
                contexto, predicado_next(cfa, sw[("body", "loop")]), z.Not(Ip)),
            "Limites de r e t": z.And(contexto, z.Not(limites))
        }
        for destino in ("body", "stop"):
            obrigacoes[f"Preservação em loop -> {destino}"] = z.And(
                I, T["loop"], predicado_next(cfa, sw[("loop", destino)]), z.Not(Ip))
        if tipo == "BitVec":
            somas_exatas = z.And(
                z.ZeroExt(2, rp) == z.ZeroExt(2, r) + 1,
                z.ZeroExt(2, tp) == z.ZeroExt(2, t) + 2,
                z.ZeroExt(2, sp) == z.ZeroExt(2, s) + z.ZeroExt(2, t) + 2
            )
            obrigacoes["Ausência de truncatura auxiliar"] = z.And(
                cfa["dominio_original"], T["body"], z.Not(somas_exatas))
        return [
            {"Tipo": tipo, "w": w, **verificar_smt(nome, formula, timeout=timeout)}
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
        mo.ui.table(resultados_alinea1, selection=None, pagination=False,
                    show_column_summaries=False)
    ])

    return (resultados_alinea1,)


@app.cell
def _(resultados_alinea1):
    # Contribuição LLM: análise dos resultados do CFA.
    _total = len(resultados_alinea1)
    _ok = sum(r["Estado"] == "OK" for r in resultados_alinea1)
    _falhas = sum(r["Estado"] == "FALHOU" for r in resultados_alinea1)
    _inconclusivos = _total - _ok - _falhas
    _conclusao = (
        "Todas as verificações foram confirmadas nas configurações consideradas."
        if _ok == _total == 77 else
        "Nem todas as 77 verificações previstas estão confirmadas."
    )
    mo.md(f"""
    ### Análise dos resultados

    Das {_total} verificações SMT, **{_ok} foram confirmadas**,
    {_falhas} falharam e {_inconclusivos} ficaram inconclusivas.
    {_conclusao} Os testes abrangem as transições, as guardas, o wp,
    a pós-condição e as obrigações indutivas, incluindo a precisão auxiliar
    em BitVec. Complementam a demonstração matemática da fidelidade do CFA.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## 2. Sistemas de CHCs

    As incógnitas $P_\ell,Q_\ell$ são predicados sobre quatro variáveis.
    Todas as cláusulas são universalmente quantificadas.

    **Pré-condições:** os predicados referem-se ao estado depois da ação.
    $$
    Init\Rightarrow wp_{system}(P_{system}),\quad
    P_a\land sw_{a,b}\Rightarrow wp_b(P_b)
    $$
    $$
    P_{stop}\equiv\Phi,\qquad P_{error}\Rightarrow\bot
    $$
    Usamos o wp do destino.

    **Pós-condições:** os predicados referem-se ao estado antes da ação.
    $$
    Q_{system}\equiv Init,\quad
    Q_a(X)\land T_a(X,X')\land sw_{a,b}(X')\Rightarrow Q_b(X')
    $$
    $$
    Q_{stop}\land\neg\Phi\Rightarrow\bot,\qquad Q_{error}\Rightarrow\bot
    $$
    Usamos a transição da origem. Cada sistema contém cinco predicados e
    nove CHCs (as equivalências de fronteira são duas cláusulas).
    O invariante não é fornecido ao Spacer.

    `SolverFor("HORN")` devolve `sat` se existe modelo, `unsat` se não
    existe e `unknown` se não decide. Para cada cláusula $C$ e modelo
    $\mathcal M$, verificamos independentemente $SAT(\neg C[\mathcal M])=unsat$.
    Abrimos a quantificação exterior com constantes novas e substituímos
    as aplicações pelos corpos das interpretações, sem `model_completion`.
    Os quantificadores internos são conservados: verificamos tipos e índices
    de De Bruijn das variáveis ligadas e rejeitamos símbolos livres não autorizados.
    As substituições de constantes novas evitam captura. Não eliminamos
    quantificadores. Só aceitamos certificados com todas as cláusulas válidas.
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
    # Contribuição LLM: resolução HORN, tempos e diagnósticos.
    def spacer(chcs, timeout=10000, procurar_ce=True):
        resultado = {
            "estado": "erro", "modelo": None, "tempo": None,
            "motivo": "", "contraexemplo": None, "timeout_ms": timeout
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
                resultado["modelo"] = solver.model()
            elif estado == z.unsat and procurar_ce:
                resultado["contraexemplo"] = procurar_contraexemplo(chcs["cfa"])
                if resultado["contraexemplo"] is None:
                    resultado["motivo"] = "Sem contraexemplo na pesquisa limitada."
            elif estado == z.unknown:
                resultado["motivo"] = solver.reason_unknown()
        except z.Z3Exception as erro:
            resultado["motivo"] = str(erro)
        return resultado

    return (spacer,)


@app.cell
def _(verificar_smt):

    # Contribuição LLM: validação independente dos certificados.
    # Suporta quantificadores e índices de De Bruijn.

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
    # Contribuição LLM: cinco testes de regressão do validador quantificado.
    _x, _y, _v, _c = z.Ints("x_teste y_teste v_teste c_teste")
    _P = z.Function("P_teste_quant", z.IntSort(), z.BoolSort())
    _sistema = {
        "cfa": {"X": (_x,)},
        "predicados": {"P": _P},
        "clausulas": {
            "Inclusão dos pares": z.ForAll([_x], _P(2 * _x)),
            "Exclusão dos ímpares": z.ForAll([_x], z.Implies(_P(2 * _x + 1), False))
        }
    }
    _casos = [
        ("Existencial válido", z.Exists([_y], _x == 2 * _y), "Validado"),
        ("Certificado inválido", z.Exists([_y], _x == 2 * _y + 1), "Inválido"),
        ("Quantificadores aninhados",
         z.Exists([_y], z.ForAll([_v], _x + _v == 2 * _y + _v)), "Validado"),
        ("Símbolo livre não autorizado", z.Exists([_y], _x == 2 * _y + _c), "Inconclusivo"),
        ("Índice sem ligação", _x == z.Var(0, z.IntSort()), "Inconclusivo")
    ]
    resultados_validador = []
    for _nome, _expr, _esperado in _casos:
        _resultado = validar_modelo(_sistema, certificado={"P": _expr})
        _obtido = _resultado["estado"]
        resultados_validador.append({
            "Teste": _nome, "Esperado": _esperado, "Obtido": _obtido,
            "Estado": "OK" if _obtido == _esperado else "FALHOU"
        })
    mo.vstack([mo.md("### Testes do validador"),
               mo.ui.table(resultados_validador, selection=None)])
    return (resultados_validador,)


@app.cell
def _(spacer, validar_modelo):
    # Contribuição LLM: execução comum das CHCs e evidências.
    def resolver(cfa, gerar, timeout=10000, procurar_ce=True):
        inicio = perf_counter()
        sistema = gerar(cfa)
        geracao = perf_counter() - inicio
        res = spacer(sistema, timeout, procurar_ce)
        val = None
        if res["estado"] == "sat":
            val = validar_modelo(sistema, res["modelo"], timeout)
        return {
            "sistema": sistema, "resolucao": res,
            "validacao": val, "geracao": geracao
        }

    def evidencias(caso, identificador, certificado=None):
        val = caso["validacao"] if certificado is None else certificado
        if val is None:
            return []
        base = {"Caso": identificador, "Origem": val["origem"]}
        linhas = [{**base, "Item": local, "Estado": "Asserção", "Detalhe": expr.sexpr()}
                  for local, expr in val["assercoes"].items()]
        linhas.extend({**base, "Item": r["Teste"], "Estado": r["Estado"],
                       "Detalhe": f"{r['Obtido']} | {r['Detalhe']}"} for r in val["clausulas"])
        linhas.extend({**base, "Item": local, "Estado": "Extração", "Detalhe": erro}
                      for local, erro in val["erros_extracao"].items())
        if val["estado"] != "Validado" and val["origem"] == "Spacer":
            modelo = caso["resolucao"]["modelo"]
            linhas.append({**base, "Item": "Modelo bruto", "Estado": val["estado"],
                           "Detalhe": modelo.sexpr() if modelo is not None else "Indisponível"})
        return linhas

    def exportar(linhas, nome):
        buffer = io.StringIO()
        if linhas:
            writer = csv.DictWriter(buffer, fieldnames=list(linhas[0]))
            writer.writeheader()
            writer.writerows(linhas)
        return mo.download(buffer.getvalue().encode("utf-8-sig"), filename=nome,
                           mimetype="text/csv", label="Exportar " + nome)

    def consultar(linhas, tracos, caso):
        if caso == "—":
            return mo.md("Selecionar uma configuração para consultar os detalhes.")
        blocos = []
        for r in linhas:
            if r["Caso"] == caso:
                titulo = escape(f"{r['Origem']} | {r['Item']} | {r['Estado']}")
                corpo = escape(r["Detalhe"])
                blocos.append(mo.Html(f'<b>{titulo}</b><pre style="white-space:pre-wrap;overflow-wrap:anywhere">{corpo}</pre>'))
        passos = [r for r in tracos if r["Caso"] == caso]
        if passos:
            blocos.append(tabela(passos))
        return mo.vstack(blocos) if blocos else mo.md("Sem detalhes.")

    def seletor(linhas, tracos=()):
        opcoes = sorted({r["Caso"] for r in linhas} | {r["Caso"] for r in tracos})
        return mo.ui.dropdown(["—"] + opcoes, value="—", label="Consultar evidências completas")

    def tabela(linhas):
        # Arredondamento apenas na apresentação; dados originais intactos.
        if not linhas:
            return mo.md("Sem resultados.")
        formatos = {k: (lambda v: f"{v:.6f}" if v is not None else "—")
                    for k in linhas[0] if k.endswith("(s)")}
        return mo.ui.table(linhas, selection=None, pagination=False,
                           format_mapping=formatos, show_download=True,
                           show_column_summaries=False, show_data_types=False)

    return (resolver, evidencias, tabela, exportar, consultar, seletor)


@app.cell
def _():
    mo.md(r"""
    ### Experiências e regressão

    Executamos 32 configurações: $w\in\{2,4,6,8\}$,
    $B\in\{2^{w-2},2^w\}$, ambas as teorias e orientações.
    Os oito casos com $w=4$ são os testes essenciais; não os repetimos
    separadamente. Esperamos `sat` para o menor limite e `unsat` para o maior.
    Usamos solvers novos, parâmetros por omissão e 10 s por consulta,
    incluindo cada cláusula da validação. Repetimos opcionalmente três vezes
    os casos decididos e calculamos a mediana se os estados concordarem.
    Os tempos de geração, resolução (`check`) e validação são separados.
    Os resumos ficam visíveis no PDF. As asserções completas e as cláusulas
    de todas as repetições podem ser consultadas por configuração e exportadas em CSV.
    Um timeout não demonstra impossibilidade de resolução. A pós-condição
    quadrática dificulta Int (aritmética não linear) e pode encarecer BitVec.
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
def _(botao_experiencias, repetir_experiencias, criar_cfa, chcs_pre,
      chcs_pos, resolver, tabela, evidencias, exportar, seletor):
    mo.stop(not botao_experiencias.value)
    # Contribuição LLM: uma experiência inclui os testes essenciais.
    resultados_desempenho = []
    casos_experimentais = []
    evidencias_alinea2, passos_alinea2, _resumo_tracos = [], [], []
    for _w in (2, 4, 6, 8):
        for _B in (2**(_w - 2), 2**_w):
            for _tipo in ("BitVec", "Int"):
                for _orientacao, _gerar in (("Pré", chcs_pre), ("Pós", chcs_pos)):
                    _cfa = criar_cfa(_w, _B, _tipo)
                    _id = f"w={_w}, B={_B}, {_tipo} {_orientacao}"
                    _esperado = "sat" if _B == 2**(_w - 2) else "unsat"
                    _inicial = resolver(_cfa, _gerar)
                    _reps = []
                    if repetir_experiencias.value and _inicial["resolucao"]["estado"] in ("sat", "unsat"):
                        _reps = [resolver(_cfa, _gerar) for _ in range(3)]
                    _estados = [c["resolucao"]["estado"] for c in _reps]
                    _mediana = None
                    if len(_reps) == 3 and all(e == _inicial["resolucao"]["estado"] for e in _estados):
                        _mediana = median(c["resolucao"]["tempo"] for c in _reps)
                    for _i, _caso in enumerate([_inicial] + _reps):
                        _r, _v = _caso["resolucao"], _caso["validacao"]
                        _s = _caso["sistema"]
                        _ce = _r["contraexemplo"]
                        _teste = "Inconclusivo"
                        if len(_s["clausulas"]) != 9 or len(_s["predicados"]) != 5:
                            _teste = "FALHOU"
                        elif _r["estado"] not in (_esperado, "unknown"):
                            _teste = "FALHOU"
                        elif _v and _v["estado"] == "Inválido":
                            _teste = "FALHOU"
                        elif (_v and _v["estado"] == "Validado") or (_r["estado"] == "unsat" and _ce):
                            _teste = "OK"
                        casos_experimentais.append((_id, _i, _caso))
                        resultados_desempenho.append({
                            "Caso": _id, "Rep": _i, "w": _w, "B": _B,
                            "Tipo": _tipo, "Orientação": _orientacao,
                            "Esperado": _esperado, "Timeout (ms)": _r["timeout_ms"],
                            "Spacer": _r["estado"], "Teste": _teste,
                            "Validação": _v["estado"] if _v else "—",
                            "CHCs válidas": (f"{sum(c['Estado'] == 'OK' for c in _v['clausulas'])}/{len(_v['clausulas'])}" if _v else "—"),
                            "Geração (s)": _caso["geracao"], "Resolução (s)": _r["tempo"],
                            "Validação (s)": _v["tempo"] if _v else None,
                            "Mediana (s)": _mediana if _i == 0 else None,
                            "Motivo": _r["motivo"], "n erro": _ce["n"] if _ce else None
                        })
                        _chave = f"{_id}, rep {_i}"
                        evidencias_alinea2.extend(evidencias(_caso, _chave))
                        if _ce:
                            _resumo_tracos.append({"Caso": _chave, "n": _ce["n"],
                                "Motivo": _ce["motivo"], "Passos": len(_ce["traco"])-1})
                            passos_alinea2.extend({"Caso": _chave, "Passo": j,
                                **dict(zip(("Local", "n", "r", "s", "t"), e))}
                                for j, e in enumerate(_ce["traco"]))
    detalhe_alinea2 = seletor(evidencias_alinea2, passos_alinea2)
    _campos = ("Caso", "Rep", "Esperado", "Spacer", "Teste", "Validação", "CHCs válidas")
    _tempos = ("Caso", "Rep", "Geração (s)", "Resolução (s)", "Validação (s)", "Mediana (s)")
    mo.vstack([
        tabela([{k: r[k] for k in _campos} for r in resultados_desempenho]),
        mo.md("### Tempos (segundos)"),
        tabela([{k: r[k] for k in _tempos} for r in resultados_desempenho]),
        mo.md("### Diagnósticos do Spacer"),
        tabela([{k: r[k] for k in ("Caso", "Rep", "Motivo")} for r in resultados_desempenho if r["Motivo"]]),
        mo.md("### Certificados e contraexemplos"),
        tabela(_resumo_tracos),
        tabela([{k: r[k] for k in ("Caso", "Origem", "Item", "Estado")} for r in evidencias_alinea2 if r["Estado"] not in ("OK", "Asserção")]),
        exportar(resultados_desempenho, "resultados_desempenho.csv"),
        exportar(evidencias_alinea2, "certificados_alinea2.csv"),
        exportar(passos_alinea2, "tracos_alinea2.csv"), detalhe_alinea2
    ])
    return (resultados_desempenho, casos_experimentais, evidencias_alinea2,
            passos_alinea2, detalhe_alinea2)


@app.cell
def _(consultar, detalhe_alinea2, evidencias_alinea2, passos_alinea2):
    consultar(evidencias_alinea2, passos_alinea2, detalhe_alinea2.value)
    return


@app.cell
def _(resultados_desempenho, tabela):
    # Contribuição LLM: análise experimental a partir das medições atuais.
    _iniciais = [r for r in resultados_desempenho if r["Rep"] == 0]
    _reps = [r for r in resultados_desempenho if r["Rep"] > 0]
    _resumo = []
    for _tipo in ("BitVec", "Int"):
        for _orientacao in ("Pré", "Pós"):
            _grupo = [r for r in _iniciais if r["Tipo"] == _tipo
                      and r["Orientação"] == _orientacao]
            _resumo.append({"Teoria": _tipo, "Orientação": _orientacao,
                **{e: sum(r["Spacer"] == e for r in _grupo)
                   for e in ("sat", "unsat", "unknown", "erro")}})

    _sat = [r for r in resultados_desempenho if r["Spacer"] == "sat"]
    _validados = sum(r["Validação"] == "Validado" for r in _sat)
    _unknown = [r for r in _iniciais if r["Spacer"] == "unknown"]
    _timeouts = sum("timeout" in r["Motivo"].lower() for r in _unknown)
    _decididos = [r for r in _iniciais if r["Spacer"] in ("sat", "unsat")]
    _bitvec = sum(r["Tipo"] == "BitVec" for r in _decididos)
    _pre = sum(r["Orientação"] == "Pré" for r in _decididos)
    _precisoes = ", ".join(map(str, sorted({r["w"] for r in _decididos})))
    _repetidos = {r["Caso"] for r in _reps}
    _estaveis = sum(
        all(rep["Spacer"] == r["Spacer"] for rep in _reps if rep["Caso"] == r["Caso"])
        for r in _iniciais if r["Caso"] in _repetidos
    )
    _essenciais = [r for r in _iniciais if r["w"] == 4]
    _ok = sum(r["Teste"] == "OK" for r in _essenciais)
    _falhas = sum(r["Teste"] == "FALHOU" for r in _essenciais)
    _inc = sum(r["Teste"] == "Inconclusivo" for r in _essenciais)
    _int = len(_decididos) - _bitvec
    _comparacao = (
        "BitVec decidiu mais configurações do que Int nesta execução."
        if _bitvec > _int else "Int decidiu mais configurações do que BitVec nesta execução."
        if _int > _bitvec else "As duas teorias decidiram o mesmo número de configurações."
    )
    mo.vstack([
        mo.md("### Análise experimental (configurações iniciais)"),
        tabela(_resumo),
        mo.md(f"""
        Foram realizadas {len(_iniciais)} consultas iniciais e {len(_reps)}
        repetições, num total de **{len(resultados_desempenho)} execuções**.
        Dos {len(_essenciais)} testes essenciais, {_ok} foram confirmados,
        {_falhas} falharam e {_inc} ficaram inconclusivos.

        {_comparacao} BitVec decidiu {_bitvec} casos e Int {_int};
        as orientações Pré e Pós decidiram, respetivamente, {_pre} e
        {len(_decididos) - _pre}. Houve decisões em w = {_precisoes or "nenhuma"}.
        Das {len(_unknown)} consultas iniciais com `unknown`, {_timeouts}
        apresentaram timeout. A pós-condição quadrática é um possível fator
        de dificuldade, mas estas experiências não isolam o seu efeito.

        Foram validados {_validados}/{len(_sat)} modelos `sat`, incluindo
        as repetições. Em {_estaveis}/{len(_repetidos)} configurações repetidas,
        todas as repetições conservaram o estado inicial.
        As medianas referem-se às três repetições adicionais concordantes.
        O número de consultas decididas não mede, por si só, a rapidez;
        os tempos e o timeout limitam a comparação a este ambiente e amostra.
        """)
    ])
    return


@app.cell
def _():
    mo.md(r"""
    ## 3. Limite máximo de segurança

    Seja $k=2^{w/2}$, logo $M=k^2-1$. O maior quadrado representável
    é $(k-1)^2$; o próximo é $k^2=M+1$. Como $s=(r+1)^2$ e o corpo
    executa quando $s\le n$, a primeira entrada com overflow é $(k-1)^2$.
    O limite $B$ é exclusivo, portanto:
    $$
    \boxed{B_{\max}(w)=(2^{w/2}-1)^2}
    $$

    **Segurança:** se $n<B_{\max}$ e $s\le n$, então
    $(r+1)^2\le n<(k-1)^2$, logo $r+2\le k-1$ e
    $s'=(r+2)^2\le(k-1)^2\le M$. Não ocorre overflow.

    **Insegurança:** para $B=B_{\max}+1$, a entrada $n=B_{\max}$
    atinge $(r,s,t)=(k-2,(k-1)^2,2k-3)$ sem overflow, passando por todos
    os quadrados anteriores. Como $s=n$, executa mais uma iteração:
    $r'=k-1$, $t'=2k-1$ e $s'=k^2=M+1$. Chega a `error`.
    A entrada permanece admissível para limites superiores, provando maximalidade.

    Utilizamos CHCs BitVec Pós (evita aritmética inteira não linear).
    Se necessário, a prova por indução verifica as obrigações de $I$ e
    $$
    I\land s\le n\land T_{body}(X,X')\land sw_{body,error}(X'),
    \qquad I\land s>n\land\neg\Phi
    $$
    ambas insatisfazíveis. Validamos cada traço de erro com consultas
    satisfazíveis $X=X_i\land X'=X_{i+1}\land T_a\land sw_{a,b}(X')$,
    incluindo a condição inicial, representabilidade e destino final.
    Executamos todas as entradas para $w=2,4,6,8,10,12$, comparando
    com `isqrt` e verificando $overflow(n)\iff n\ge B_{\max}$.
    A indução é também executada quando o Spacer consegue concluir, para regressão.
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
def _(estado_concreto, predicado_next, verificar_smt, invariante_ciclo, validar_invariante):
    # Contribuição LLM: validação formal de traços e prova indutiva.
    def validar_traco(cfa, traco, timeout=10000):
        if not traco or traco[0][0] != "system" or traco[-1][0] != "error":
            return "Inválido", "Locais inicial/final incorretos."
        X, X_next = cfa["X"], cfa["X_next"]
        T, sw = cfa["transicoes"], cfa["guardas"]
        # Verificar a representabilidade antes de converter em BitVec.
        for i, (local, *valores) in enumerate(traco):
            if local not in cfa["locais"] or len(valores) != len(X):
                return "Inválido", f"Estado mal formado no passo {i}."
            for j, (variavel, valor) in enumerate(zip(X, valores)):
                if type(valor) is not int or valor < 0:
                    return "Inválido", f"Valor inválido no passo {i}."
                if z.is_bv(variavel) and valor >= 2**variavel.size():
                    return "Inválido", f"Truncatura no passo {i}."
                if valor > cfa["M"] and not (local == "error" and j == 2):
                    return "Inválido", f"Domínio violado no passo {i}."
        inicial = z.And(cfa["estado_inicial"], estado_concreto(X, traco[0][1:]))
        resultados = [verificar_smt("Estado inicial", inicial, z.sat, timeout)]
        for i, (atual, seguinte) in enumerate(zip(traco, traco[1:])):
            a, *entrada = atual
            b, *saida = seguinte
            if (a, b) not in sw:
                return "Inválido", f"Ramo inexistente: {a} -> {b}."
            passo = z.And(estado_concreto(X, entrada), estado_concreto(X_next, saida),
                         T[a], predicado_next(cfa, sw[(a, b)]))
            resultados.append(verificar_smt(f"Passo {i}: {a} -> {b}", passo, z.sat, timeout))
        falhas = [r for r in resultados if r["Estado"] != "OK"]
        if falhas:
            estado = "Inválido" if any(r["Estado"] == "FALHOU" for r in falhas) else "Inconclusivo"
            return estado, str(falhas)
        return "Validado", f"{len(traco) - 1} transições verificadas."

    def provar_seguranca_indutiva(cfa, timeout=10000):
        resultados = validar_invariante(cfa["w"], cfa["tipo"], timeout, B=cfa["B"])
        I, sw = invariante_ciclo(cfa), cfa["guardas"]
        obrigacoes = {
            "Inacessibilidade de error": z.And(
                I, sw[("loop", "body")], cfa["transicoes"]["body"],
                predicado_next(cfa, sw[("body", "error")])),
            "Correção parcial em stop": z.And(I, sw[("loop", "stop")],
                                              z.Not(cfa["postcondicao"]))
        }
        resultados.extend([
            {"Tipo": cfa["tipo"], "w": cfa["w"],
             **verificar_smt(nome, formula, timeout=timeout)}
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
def _(botao_alinea3, B_max, criar_cfa, chcs_pos, resolver, executar_programa,
      validar_exaustivamente, validar_traco, provar_seguranca_indutiva,
      tabela, evidencias, exportar, seletor):
    mo.stop(not botao_alinea3.value)
    # Contribuição LLM: segurança, indução e traços (sem pesquisa duplicada).
    resultados_exaustivos = []
    resultados_seguranca = []
    obrigacoes_alinea3 = []
    tracos_alinea3 = []
    casos_seguranca = []
    evidencias_alinea3 = []
    for _w in (2, 4, 6, 8, 10, 12):
        _B = B_max(_w)
        resultados_exaustivos.append(validar_exaustivamente(_w))
        for _limite in (_B, _B + 1):
            _cfa = criar_cfa(_w, _limite, "BitVec")
            _caso = resolver(_cfa, chcs_pos, procurar_ce=False)
            casos_seguranca.append(_caso)
            _r, _v = _caso["resolucao"], _caso["validacao"]
            _prova = "Inconclusiva"
            _metodo = "—"
            _regressao = "—"
            if _limite == _B:
                _obs = provar_seguranca_indutiva(_cfa)
                obrigacoes_alinea3.extend(_obs)
                _inducao = all(r["Estado"] == "OK" for r in _obs)
                _regressao = f"{sum(r['Estado'] == 'OK' for r in _obs)}/{len(_obs)}"
                if _r["estado"] == "unsat":
                    _prova = "Contradição a investigar"
                elif _v and _v["estado"] == "Validado":
                    _prova, _metodo = "Seguro", "CHCs"
                elif _inducao:
                    _prova, _metodo = "Seguro", "Indução"
            else:
                _estado, _, _traco = executar_programa(_B, _w)
                _validade, _detalhe = validar_traco(_cfa, _traco)
                tracos_alinea3.append({
                    "w": _w, "B": _limite, "n": _B, "Traço": _traco,
                    "Validação": _validade, "Detalhe": _detalhe
                })
                _regressao = _validade
                if _estado == "overflow" and _validade == "Validado":
                    _prova, _metodo = "Inseguro", "Traço"
                    if _r["estado"] == "sat":
                        _prova = "Contradição a investigar"
            resultados_seguranca.append({
                "w": _w, "B": _limite, "Spacer": _r["estado"],
                "Prova": _prova, "Método": _metodo, "Regressão": _regressao,
                "Resolução (s)": _r["tempo"], "Motivo": _r["motivo"]
            })
            evidencias_alinea3.extend(evidencias(_caso, f"w={_w}, B={_limite}"))
            resultados_seguranca[-1]["Modelo"] = _v["estado"] if _v else "—"
            resultados_seguranca[-1]["CHCs válidas"] = (
                f"{sum(c['Estado'] == 'OK' for c in _v['clausulas'])}/{len(_v['clausulas'])}" if _v else "—")
    passos_alinea3 = [{"Caso": f"w={t['w']}, B={t['B']}", "Passo": i,
                       **dict(zip(("Local", "n", "r", "s", "t"), e))}
                      for t in tracos_alinea3 for i, e in enumerate(t["Traço"])]
    detalhe_alinea3 = seletor(evidencias_alinea3, passos_alinea3)
    mo.vstack([
        mo.md("### Validação exaustiva"),
        tabela([{k: r[k] for k in ("w", "Entradas", "Seguras", "Overflows",
                                  "Primeiro overflow", "Falhas", "Estado")}
                for r in resultados_exaustivos]),
        tabela([{ "w": r["w"], "Detalhe": r["Detalhe"]} for r in resultados_exaustivos if r["Falhas"]]),
        mo.md("### Provas de segurança e insegurança"),
        tabela([{k: r[k] for k in ("w", "B", "Spacer", "Prova", "Método", "Regressão")} for r in resultados_seguranca]),
        tabela([{k: r[k] for k in ("w", "B", "Modelo", "CHCs válidas", "Resolução (s)", "Motivo")} for r in resultados_seguranca]),
        mo.md("### Obrigações indutivas"), tabela(obrigacoes_alinea3),
        mo.md("### Traços de erro"),
        tabela([{"w": t["w"], "n": t["n"], "Passos": len(t["Traço"])-1,
                 "Validação": t["Validação"], "Detalhe": t["Detalhe"]}
                for t in tracos_alinea3]),
        mo.md("Exemplo completo para w=4:"),
        tabela([dict(zip(("Local", "n", "r", "s", "t"), e))
                for t in tracos_alinea3 if t["w"] == 4 for e in t["Traço"]]),
        tabela([{k: r[k] for k in ("Caso", "Origem", "Item", "Estado")} for r in evidencias_alinea3 if r["Estado"] not in ("OK", "Asserção")]),
        exportar(evidencias_alinea3, "certificados_alinea3.csv"),
        exportar(passos_alinea3, "tracos_alinea3.csv"), detalhe_alinea3
    ])
    return (resultados_exaustivos, resultados_seguranca, obrigacoes_alinea3,
            tracos_alinea3, casos_seguranca, evidencias_alinea3, passos_alinea3, detalhe_alinea3)


@app.cell
def _(consultar, detalhe_alinea3, evidencias_alinea3, passos_alinea3):
    consultar(evidencias_alinea3, passos_alinea3, detalhe_alinea3.value)
    return


@app.cell
def _(resultados_exaustivos, resultados_seguranca, obrigacoes_alinea3, tracos_alinea3):
    # Contribuição LLM: síntese experimental da segurança.
    _total = len(resultados_exaustivos)
    _entradas = sum(r["Entradas"] for r in resultados_exaustivos)
    _seguras = sum(r["Seguras"] for r in resultados_exaustivos)
    _overflows = sum(r["Overflows"] for r in resultados_exaustivos)
    _falhas = sum(r["Falhas"] for r in resultados_exaustivos)
    _limites = sum(r["Primeiro overflow"] == r["B_max"] for r in resultados_exaustivos)
    _chcs = [str(r["w"]) for r in resultados_seguranca
             if r["Prova"] == "Seguro" and r["Método"] == "CHCs"]
    _inducao = [str(r["w"]) for r in resultados_seguranca
                if r["Prova"] == "Seguro" and r["Método"] == "Indução"]
    _seguranca = sum(r["Prova"] == "Seguro" for r in resultados_seguranca)
    _inseguranca = sum(r["Prova"] == "Inseguro" for r in resultados_seguranca)
    _obs = sum(r["Estado"] == "OK" for r in obrigacoes_alinea3)
    _tracos = sum(r["Validação"] == "Validado" for r in tracos_alinea3)
    _confirmado = (_total == 6 and _falhas == 0 and _limites == _total
                   and _seguranca == _inseguranca == _tracos == _total
                   and _obs == len(obrigacoes_alinea3) == 48)
    _conclusao = (
        "Os resultados confirmam o limite exclusivo deduzido nas seis precisões."
        if _confirmado else "Nem todas as verificações previstas estão confirmadas."
    )
    mo.md(f"""
    ### Análise dos resultados

    Foram analisadas **{_entradas} entradas**: {_seguras} seguras e
    {_overflows} com overflow, com {_falhas} falhas de validação.
    O primeiro overflow coincidiu com B_max em {_limites}/{_total} precisões.
    A segurança foi demonstrada em {_seguranca}/{_total}: por CHCs em
    w = {", ".join(_chcs) or "nenhum"} e por indução em
    w = {", ".join(_inducao) or "nenhum"}.

    A prova indutiva, verificada mesmo quando há um certificado automático,
    confirmou {_obs}/{len(obrigacoes_alinea3)} obrigações. A insegurança
    para B_max + 1 foi demonstrada em {_inseguranca}/{_total} precisões,
    com {_tracos}/{len(tracos_alinea3)} traços formalmente validados.
    {_conclusao} As provas alternativas não alteram o estado do Spacer.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## 4. Terminação

    Consideramos $B=2^w$, incluindo overflow. Seja $k=2^{w/2}$.
    O ranking em Int é $\rho(X)=k-1-r$, inicialmente $k-1$.
    Pelo invariante, $(r+1)^2=s\le k^2-1$, logo $r\le k-2$ e
    $\rho\ge1$ à entrada do ciclo. A ação de `body` estabelece
    $r'=r+1\le k-1$, portanto
    $$
    0\le\rho(X')=\rho(X)-1<\rho(X).
    $$
    Isto inclui a iteração com overflow. O único ciclo do CFA passa por
    `body`, embora `loop -> body` preserve o ranking. Uma execução infinita
    implicaria uma descida infinita nos naturais, que são bem fundados.
    As ações são totais, a guarda inicial é satisfeita e as guardas dos
    restantes locais não terminais são complementares. Assim termina em
    `stop` ou `error`, em no máximo $k-1$ iterações (seguras: $k-2$).
    Int evita underflow; a fidelidade à precisão original foi provada na alínea 1.

    Das CHCs Pós conservamos as sete cláusulas de acessibilidade e
    retiramos as duas obrigações terminais. Acrescentamos:
    $$
    Q_{loop}(X)\land\rho(X)<0\Rightarrow\bot
    $$
    $$
    Q_{body}(X)\land T_{body}(X,X')\land\rho(X')<0\Rightarrow\bot
    $$
    $$
    Q_{body}(X)\land T_{body}(X,X')\land\rho(X')\ge\rho(X)\Rightarrow\bot
    $$
    São dez CHCs, cinco predicados. O certificado explícito alternativo é
    $(Init,I,I\land s\le n,I\land s>n,\top)$ na ordem dos locais do CFA.
    Validamos também esse certificado em todas as precisões como regressão.
    `error` é terminal, não um contraexemplo à terminação. `unsat` neste
    sistema não constitui por si só prova de não terminação.
    Escolhemos ranking em vez de look-aheads por dispormos de uma medida
    estritamente decrescente já conhecida, reutilizando a infraestrutura.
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
def _(chcs_terminacao, invariante_ciclo, resolver, validar_modelo):
    # Contribuição LLM: prova automática e regressão do certificado explícito.
    def validar_terminacao(cfa, timeout=10000):
        caso = resolver(cfa, chcs_terminacao, timeout, procurar_ce=False)
        sistema = caso["sistema"]
        if len(sistema["clausulas"]) != 10 or len(sistema["predicados"]) != 5:
            raise ValueError("Estrutura incorreta das CHCs de terminação.")
        I, sw = invariante_ciclo(cfa), cfa["guardas"]
        certificado = {
            "system": cfa["estado_inicial"], "loop": I,
            "body": z.And(I, sw[("loop", "body")]),
            "stop": z.And(I, sw[("loop", "stop")]),
            "error": z.BoolVal(True)
        }
        explicito = validar_modelo(sistema, timeout=timeout, certificado=certificado)
        automatico = caso["validacao"]
        estado = caso["resolucao"]["estado"]
        conclusao, metodo = "Inconclusiva", "—"
        if estado == "unsat":
            conclusao = "Contradição a investigar"
        elif automatico and automatico["estado"] == "Inválido":
            conclusao = "Certificado inválido — investigar"
        elif automatico and automatico["estado"] == "Validado":
            conclusao, metodo = "Demonstrada", "Spacer"
        elif explicito["estado"] == "Validado":
            conclusao, metodo = "Demonstrada", "Certificado explícito"
        elif explicito["estado"] == "Inválido":
            conclusao = "Certificado inválido — investigar"
        return {**caso, "explicito": explicito, "conclusao": conclusao,
                "metodo": metodo}

    return (validar_terminacao,)


@app.cell
def _():

    botao_alinea4 = mo.ui.run_button(
        label="Executar provas de terminação"
    )

    botao_alinea4
    return (botao_alinea4,)


@app.cell
def _(botao_alinea4, criar_cfa, validar_terminacao, tabela, evidencias, exportar, seletor):
    mo.stop(not botao_alinea4.value)
    resultados_terminacao = []
    _linhas, evidencias_alinea4, _certificados = [], [], []
    for _w in (2, 4, 6, 8, 10, 12):
        _caso = validar_terminacao(criar_cfa(_w, 2**_w, "Int"))
        resultados_terminacao.append(_caso)
        _r, _v, _exp = _caso["resolucao"], _caso["validacao"], _caso["explicito"]
        _linhas.append({
            "w": _w, "B": 2**_w, "Spacer": _r["estado"],
            "Prova": _caso["conclusao"], "Método": _caso["metodo"],
            "Máx. iterações": 2**(_w // 2) - 1,
            "Automático": _v["estado"] if _v else "—",
            "Explícito": _exp["estado"], "Resolução (s)": _r["tempo"]
        })
        for _cert in (_v, _exp):
            if _cert is not None:
                _certificados.append({"w": _w, "Origem": _cert["origem"],
                    "Validação": _cert["estado"], "CHCs válidas":
                    f"{sum(c['Estado'] == 'OK' for c in _cert['clausulas'])}/{len(_cert['clausulas'])}"})
        evidencias_alinea4.extend(evidencias(_caso, f"w={_w}"))
        evidencias_alinea4.extend(evidencias(_caso, f"w={_w}", _exp))
        _linhas[-1]["Motivo"] = _r["motivo"]
    detalhe_alinea4 = seletor(evidencias_alinea4)
    mo.vstack([
        tabela([{k: r[k] for k in ("w", "B", "Spacer", "Prova", "Método", "Máx. iterações")} for r in _linhas]),
        tabela(_certificados),
        tabela([{k: r[k] for k in ("w", "Resolução (s)", "Motivo")} for r in _linhas]),
        tabela([{k: r[k] for k in ("Caso", "Origem", "Item", "Estado")} for r in evidencias_alinea4 if r["Estado"] not in ("OK", "Asserção")]),
        exportar(evidencias_alinea4, "certificados_alinea4.csv"), detalhe_alinea4
    ])
    return (resultados_terminacao, evidencias_alinea4, detalhe_alinea4)


@app.cell
def _(consultar, detalhe_alinea4, evidencias_alinea4):
    consultar(evidencias_alinea4, [], detalhe_alinea4.value)
    return


@app.cell
def _(resultados_terminacao):
    # Contribuição LLM: análise das provas e dos certificados de terminação.
    _total = len(resultados_terminacao)
    _sat = sum(r["resolucao"]["estado"] == "sat" for r in resultados_terminacao)
    _autos = [r["validacao"] for r in resultados_terminacao if r["validacao"] is not None]
    _explicitos = [r["explicito"] for r in resultados_terminacao]
    _auto_validos = sum(v["estado"] == "Validado" for v in _autos)
    _exp_validos = sum(v["estado"] == "Validado" for v in _explicitos)
    _ca = [c for v in _autos for c in v["clausulas"]]
    _ce = [c for v in _explicitos for c in v["clausulas"]]
    _ok_auto = sum(c["Estado"] == "OK" for c in _ca)
    _ok_exp = sum(c["Estado"] == "OK" for c in _ce)
    _alternativas = sum(r["metodo"] == "Certificado explícito"
                        and r["conclusao"] == "Demonstrada" for r in resultados_terminacao)
    _demonstradas = sum(r["conclusao"] == "Demonstrada" for r in resultados_terminacao)
    mo.md(f"""
    ### Análise dos resultados

    O Spacer devolveu `sat` em {_sat}/{_total} configurações.
    Foram validados {_auto_validos}/{len(_autos)} certificados automáticos,
    com {_ok_auto}/{len(_ca)} cláusulas confirmadas. Os certificados explícitos,
    também verificados para regressão, tiveram {_exp_validos}/{len(_explicitos)}
    modelos válidos e {_ok_exp}/{len(_ce)} cláusulas confirmadas.
    O certificado explícito foi o método principal em {_alternativas} casos.

    A terminação foi demonstrada em **{_demonstradas}/{_total} precisões**,
    incluindo execuções que terminam por overflow. A ausência da pós-condição
    quadrática no sistema HORN de terminação permite utilizar aritmética linear
    inteira, o que pode explicar diferenças de desempenho face à alínea 2.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## 5. Conclusão

    Representámos o programa por um CFA parametrizado e construímos CHCs
    orientadas às pré-condições e às pós-condições, em BitVec e Int.
    Os certificados são verificados independentemente, incluindo interpretações
    quantificadas. As demonstrações matemáticas estabelecem

    $$
    B_{\max}(w)=(2^{w/2}-1)^2,\qquad \rho(X)=2^{w/2}-1-r.
    $$

    Combinando segurança, correção parcial e terminação, obtemos correção total
    para $0\le n<B\le B_{\max}(w)$: o programa termina normalmente e devolve
    $r=\lfloor\sqrt n\rfloor$. Para limites superiores, a terminação mantém-se,
    mas existem entradas com overflow. As demonstrações são gerais para w
    positivo e par; as evidências computacionais e a análise experimental
    referem-se às configurações efetivamente executadas, nas respetivas alíneas.

    ## 6. Limitações

    - Consideramos inteiros sem sinal e precisões positivas e pares.
    - A validação exaustiva vai até 12 bits, dado o crescimento exponencial
      do número de entradas; as experiências comparativas da alínea 2 vão até 8 bits.
    - A resolução HORN e a validação SMT de fórmulas quantificadas podem atingir
      o timeout. Um resultado inconclusivo não demonstra impossibilidade.
    - Os tempos dependem do ambiente, da amostra e dos parâmetros utilizados;
      não permitem estabelecer uma superioridade universal de uma abordagem.

    Quando aplicável, as provas alternativas são verificadas independentemente,
    mantendo-se inalterado o resultado original do Spacer.

    ## 7. Reprodutibilidade

    Executar `marimo edit raiz_quadrada.py` no ambiente configurado, ou
    `uv run marimo edit --sandbox raiz_quadrada.py`. Executar os quatro botões,
    ativar as três repetições adicionais na alínea 2 e guardar os resultados.
    As versões das bibliotecas, o ambiente e o timeout constam da secção experimental.
    Exportar os resultados de desempenho, certificados e traços em CSV.
    Para o PDF, deixar os seletores de detalhes na opção inicial (—).

    ## 8. Contribuição da LLM

    Utilizámos o ChatGPT (OpenAI) como colaborador técnico e pedagógico.

    | Componente | Contribuição da LLM |
    |---|---|
    | CFA | Formulação, representação parametrizada e verificações SMT |
    | CHCs | Duas orientações e implementação da resolução |
    | Certificados | Validação independente e suporte de quantificadores |
    | Segurança | Dedução de B_max, indução e validação exaustiva |
    | Contraexemplos | Construção e validação formal dos traços de erro |
    | Terminação | Ranking, CHCs e certificado explícito |
    | Experimentação | Organização das experiências e análise dos resultados |
    | Revisão | Refatoração, apresentação e documentação académica |

    As contribuições de código estão identificadas nos comentários. O grupo
    discutiu e aprovou as decisões de modelação, executou as versões do notebook,
    recolheu os resultados e identificou problemas de validação e apresentação.
    Em particular, identificou a rejeição de expressões quantificadas e comunicou
    os diagnósticos que orientaram a correção. A execução das verificações e a
    recolha de dados experimentais foram realizadas pelo grupo.

    ### Diálogos utilizados

    - Desenvolvimento do Exercício 2: **[https://chatgpt.com/share/6b142a43-3038-83ed-b9ab-c1f35a8bca0f]**

    As ligações documentam as decisões, propostas, correções e justificações.
    """)
    return


if __name__ == "__main__":
    app.run()
