import Base
import ../../Order.bend as O
import ../../Free.bend as R

# bendbis and upstream Bend (~/src/bendbis-laws, impl/adj/, 2026-12-06),
# as a toy that keeps its shape. A program is a list of declarations;
# upstream has DDef, bendbis has one addition more, `import F64` (DF64),
# whose definition in plain Bend is a few declarations of its own (f64).
#
#   lower    G: every addition replaced by its definition, a fold over the
#            declarations (bendbis's Fold.bend): R.ext of decl.low into
#            (programs, ++), so it is the unique homomorphism that does
#            this to one declaration.
#   book     what a program means (bendbis's B.core): the numbers of its
#            definitions, None where it names what it does not define (an
#            addition, to upstream).
#   Up       upstream's programs: the plain ones (with the proof).
#   F        Up -> programs, the inclusion; G programs -> Up, the lowering.
#   mu, mb   their meanings: upstream's book of the program, bendbis's
#            book of its lowering (so G's square holds by how bendbis's
#            meaning is defined, as bendbis's README says of B.core).
#
# What is not modelled: bendbis's reader, its text (Lower.text), the
# command's linker (fold.link), the checker's verdict and the lanes; and
# a program bendbis cannot lower (bendbis's `out`): here every program
# lowers.

type Decl is Data:
  DDef{n: Nat}
  DF64{}

# F64's definition in plain Bend
def f64() -> List<&2, Decl>:
  [DDef{640n}, DDef{641n}]

def decl.low(d: Decl) -> List<&2, Decl>:
  match d:
    case DDef{n}:
      [DDef{n}]
    case DF64{}:
      f64()

def app(k: List<&2, Decl>, l: List<&2, Decl>) -> List<&2, Decl>:
  List.append(&2, Decl, k, l)

# G, the lowering: the fold over declarations
def lower(p: List<&2, Decl>) -> List<&2, Decl>:
  R.ext(~Decl, ~List<&2, Decl>, ~app, ~Nil{}, ~decl.low, p)

def plain.d(d: Decl) -> Bool:
  match d:
    case DDef{n}:
      True{}
    case DF64{}:
      False{}

def plain(p: List<&2, Decl>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case d <> t:
      Bool.and(plain.d(d), plain(t))

def nums(p: List<&2, Decl>) -> List<&2, Nat>:
  match p:
    case Nil{}:
      Nil{}
    case d <> t:
      match d:
        case DDef{n}:
          n <> nums(t)
        case DF64{}:
          nums(t)

def book.at(b: Bool, p: List<&2, Decl>) -> Maybe<&2, List<&2, Nat>>:
  match b:
    case True{}:
      Some{nums(p)}
    case False{}:
      None{}

# a program's meaning: its book, where it names nothing it does not define
def book(+p: List<&2, Decl>) -> Maybe<&2, List<&2, Nat>>:
  book.at(plain(p), p)

# upstream's programs
type Up is Data:
  Up{+p: List<&2, Decl>, +pl: {plain(p) == True{} : Bool}}

def Up.prog(u: Up) -> List<&2, Decl>:
  match u:
    case Up{p, pl}:
      p

# Facts of the lowering --------------------------------------------------------

def ft.at(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def ft(e: {False{} == True{} : Bool}) -> Empty:
  %e : ft.at(_)
  Unit{}

def and.l(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def and.r(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      Empty.absurd({b == True{} : Bool}, ft(e))


def and.tt(a: Bool, b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      eb
    case False{}:
      Empty.absurd({Bool.and(False{}, b) == True{} : Bool}, ft(ea))

# a plain declaration is its own lowering
def low.plain.d(+d: Decl, e: {plain.d(d) == True{} : Bool}) -> {decl.low(d) == [d] : List<&2, Decl>}:
  match d:
    case DDef{n}:
      {==}
    case DF64{}:
      Empty.absurd({decl.low(DF64{}) == [DF64{}] : List<&2, Decl>}, ft(e))

# lowering leaves a plain program as it is (bendbis's lower_plain)
def lower.plain(+p: List<&2, Decl>, +e: {plain(p) == True{} : Bool}) -> {lower(p) == p : List<&2, Decl>}:
  match p:
    case Nil{}:
      {==}
    case +d <> +t:
      %Equal.sym(List<&2, Decl>, decl.low(d), [d], low.plain.d(d, and.l(plain.d(d), plain(t), e))) : {app(_, lower(t)) == d <> t : List<&2, Decl>}
      %Equal.sym(List<&2, Decl>, lower(t), t, lower.plain(t, and.r(plain.d(d), plain(t), e))) : {app([d], _) == d <> t : List<&2, Decl>}
      {==}

# plain programs appended are plain
def plain.app(+p: List<&2, Decl>, +q: List<&2, Decl>, +ep: {plain(p) == True{} : Bool}, eq: {plain(q) == True{} : Bool}) -> {plain(app(p, q)) == True{} : Bool}:
  match p:
    case Nil{}:
      eq
    case +d <> +t:
      and.tt(plain.d(d), plain(app(t, q)), and.l(plain.d(d), plain(t), ep), plain.app(t, q, and.r(plain.d(d), plain(t), ep), eq))

def low.d.plain(d: Decl) -> {plain(decl.low(d)) == True{} : Bool}:
  match d:
    case DDef{n}:
      {==}
    case DF64{}:
      {==}

# a lowering has no addition
def lower.is.plain(+p: List<&2, Decl>) -> {plain(lower(p)) == True{} : Bool}:
  match p:
    case Nil{}:
      {==}
    case +d <> +t:
      plain.app(decl.low(d), lower(t), low.d.plain(d), lower.is.plain(t))

# F and G, the two languages --------------------------------------------------

def F(u: Up) -> List<&2, Decl>:
  Up.prog(u)

def G.at(+q: List<&2, Decl>) -> Up:
  Up{lower(q), lower.is.plain(q)}

def G(q: List<&2, Decl>) -> Up:
  G.at(q)

def mu(u: Up, x: Unit) -> Maybe<&2, List<&2, Nat>>:
  book(Up.prog(u))

def mb(q: List<&2, Decl>, x: Unit) -> Maybe<&2, List<&2, Nat>>:
  book(lower(q))
