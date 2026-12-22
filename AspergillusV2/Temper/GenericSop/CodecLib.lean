import AspergillusV2.Temper.GenericSop.Types
/-! Generic SOP codec and wire-format library template (`AspergillusV2.Temper.GenericSop.CodecLib`). -/
namespace AspergillusV2.Temper.GenericSop
open AspergillusV2.Types.Values

/-- Emit the datatype-generic `SopCodec` / `SopWireOps` / `SopCodecs` combinator library
    assuming `SopNP`, `SopNS`, and `SopEquiv` from `CoreLib` are in scope. -/
def sopCodecLibDecl (isPrivate : Bool) : SopLibraryDecl :=
  let v := if isPrivate then "private " else ""
  let rest :=
    " (E D W T : Type) where\n  enc : T → Except E W\n  dec : W → Except D T\n  dec_enc : ∀ x w, enc x = .ok w → dec w = .ok x\n" ++
    v ++ "inductive SopTag where\n  | zero : SopTag\n  | succ : SopTag → SopTag\n" ++
    v ++ "structure SopWireOps (E D W : Type) where\n  mkTag : SopTag → Except E W\n  mkArr : List W → W\n" ++
    "  splitArr : W → Except D (List W)\n  parseTag : W → Except D SopTag\n  badShape : D\n" ++
    "  split_mkArr : ∀ xs, splitArr (mkArr xs) = .ok xs\n  parse_mkTag : ∀ n w, mkTag n = .ok w → parseTag w = .ok n\n" ++
    v ++ "inductive SopCodecs (E D W : Type) : List (List Type) → Type 1 where\n  | nil : SopCodecs E D W []\n" ++
    "  | cons : {xs : List Type} → {xss : List (List Type)} → SopNP (SopCodec E D W) xs → SopCodecs E D W xss → SopCodecs E D W (xs :: xss)\n" ++
    v ++ "def sopNP_enc {E D W : Type} {xs : List Type} : SopNP (SopCodec E D W) xs → SopNP id xs → Except E (List W)\n  | .nil, .nil => .ok []\n" ++
    "  | .cons c cs, .cons v vs => match c.enc v with | .error e => .error e | .ok w => match sopNP_enc cs vs with | .error e => .error e | .ok ws => .ok (w :: ws)\n" ++
    v ++ "def sopNP_dec {E D W : Type} (bad : D) {xs : List Type} : SopNP (SopCodec E D W) xs → List W → Except D (SopNP id xs)\n" ++
    "  | .nil, [] => .ok .nil\n  | .nil, _ :: _ => .error bad\n  | .cons _ _, [] => .error bad\n" ++
    "  | .cons c cs, w :: ws => match c.dec w with | .error e => .error e | .ok v => match sopNP_dec bad cs ws with | .error e => .error e | .ok vs => .ok (.cons v vs)\n" ++
    v ++ "theorem sopNP_dec_enc {E D W : Type} (bad : D) {xs : List Type} : (cs : SopNP (SopCodec E D W) xs) → (vs : SopNP id xs) → (ws : List W) → sopNP_enc cs vs = .ok ws → sopNP_dec bad cs ws = .ok vs\n" ++
    "  | .nil, .nil, _, h => by simp [sopNP_enc] at h; simp [sopNP_dec, h]\n" ++
    "  | .cons c cs, .cons v vs, _, h => by unfold sopNP_enc at h; cases h1 : c.enc v <;> simp [h1] at h; cases h2 : sopNP_enc cs vs <;> simp [h2] at h; simp [sopNP_dec, ← h, c.dec_enc _ _ h1, sopNP_dec_enc bad cs vs _ h2]\n" ++
    v ++ "def sopNS_encTag {E D W : Type} {xss : List (List Type)} : SopCodecs E D W xss → SopNS (SopNP id) xss → Except E (SopTag × List W)\n" ++
    "  | .cons c _, .here vs => match sopNP_enc c vs with | .error e => .error e | .ok ws => .ok (.zero, ws)\n" ++
    "  | .cons _ cs, .there r => match sopNS_encTag cs r with | .error e => .error e | .ok (n, ws) => .ok (.succ n, ws)\n" ++
    v ++ "def sopNS_decTag {E D W : Type} (bad : D) {xss : List (List Type)} : SopCodecs E D W xss → SopTag → List W → Except D (SopNS (SopNP id) xss)\n" ++
    "  | .nil, _n, _ws => .error bad\n  | .cons c _, .zero, ws => match sopNP_dec bad c ws with | .error e => .error e | .ok vs => .ok (.here vs)\n" ++
    "  | .cons _ cs, .succ n, ws => match sopNS_decTag bad cs n ws with | .error e => .error e | .ok r => .ok (.there r)\n" ++
    v ++ "theorem sopNS_decTag_encTag {E D W : Type} (bad : D) {xss : List (List Type)} : (cs : SopCodecs E D W xss) → (r : SopNS (SopNP id) xss) → (n : SopTag) → (ws : List W) → sopNS_encTag cs r = .ok (n, ws) → sopNS_decTag bad cs n ws = .ok r\n" ++
    "  | .cons c _, .here vs, _, _, h => by unfold sopNS_encTag at h; cases h1 : sopNP_enc c vs <;> simp [h1] at h; rcases h with ⟨rfl, rfl⟩; simp [sopNS_decTag, sopNP_dec_enc bad c vs _ h1]\n" ++
    "  | .cons _ cs, .there r, _, _, h => by unfold sopNS_encTag at h; cases h1 : sopNS_encTag cs r with | error e => simp [h1] at h | ok p => rcases p with ⟨m, ws'⟩; simp [h1] at h; rcases h with ⟨rfl, rfl⟩; simp [sopNS_decTag, sopNS_decTag_encTag bad cs r m ws' h1]\n" ++
    v ++ "def sopNS_enc {E D W : Type} (ops : SopWireOps E D W) {xss : List (List Type)} (cs : SopCodecs E D W xss) (r : SopNS (SopNP id) xss) : Except E W :=\n" ++
    "  match sopNS_encTag cs r with | .error e => .error e | .ok (n, ws) => match ops.mkTag n with | .error e => .error e | .ok tw => .ok (ops.mkArr (tw :: ws))\n" ++
    v ++ "def sopNS_dec {E D W : Type} (ops : SopWireOps E D W) {xss : List (List Type)} (cs : SopCodecs E D W xss) (w : W) : Except D (SopNS (SopNP id) xss) :=\n" ++
    "  match ops.splitArr w with | .error e => .error e | .ok [] => .error ops.badShape | .ok (tw :: ws) => match ops.parseTag tw with | .error e => .error e | .ok n => sopNS_decTag ops.badShape cs n ws\n" ++
    v ++ "theorem sopNS_dec_enc {E D W : Type} (ops : SopWireOps E D W) {xss : List (List Type)} (cs : SopCodecs E D W xss) (r : SopNS (SopNP id) xss) (w : W) (h : sopNS_enc ops cs r = .ok w) : sopNS_dec ops cs w = .ok r := by\n" ++
    "  unfold sopNS_enc at h; cases h1 : sopNS_encTag cs r with | error e => simp [h1] at h | ok p => rcases p with ⟨n, ws⟩; simp [h1] at h; cases h2 : ops.mkTag n with | error e => simp [h2] at h | ok tw => simp [h2] at h; simp [sopNS_dec, ← h, ops.split_mkArr, ops.parse_mkTag n tw h2, sopNS_decTag_encTag ops.badShape cs r n ws h1]\n" ++
    v ++ "def sopEquiv_enc {E D W T : Type} {code : List (List Type)} (ops : SopWireOps E D W) (eqv : SopEquiv T code) (cs : SopCodecs E D W code) (x : T) : Except E W := sopNS_enc ops cs (eqv.toRep x)\n" ++
    v ++ "def sopEquiv_dec {E D W T : Type} {code : List (List Type)} (ops : SopWireOps E D W) (eqv : SopEquiv T code) (cs : SopCodecs E D W code) (w : W) : Except D T :=\n" ++
    "  match sopNS_dec ops cs w with | .error e => .error e | .ok r => .ok (eqv.ofRep r)\n" ++
    v ++ "theorem sopEquiv_dec_enc {E D W T : Type} {code : List (List Type)} (ops : SopWireOps E D W) (eqv : SopEquiv T code) (cs : SopCodecs E D W code) (x : T) (w : W) (h : sopEquiv_enc ops eqv cs x = .ok w) : sopEquiv_dec ops eqv cs w = .ok x := by\n" ++
    "  unfold sopEquiv_dec; rw [sopNS_dec_enc ops cs (eqv.toRep x) w h]; exact congrArg Except.ok (eqv.left_inv x)\n"
  { symbolName := NonEmptyText.ofLiteral "SopCodec"
    source := if isPrivate then NonEmptyText.prependLiteral "private structure SopCodec" rest
              else NonEmptyText.prependLiteral "structure SopCodec" rest }

end AspergillusV2.Temper.GenericSop
