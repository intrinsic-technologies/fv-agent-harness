import Harness.Proofs.ToolsSharedWrites

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}
variable {tool : Tool} {d : ObjData} {st pc : Nat} {v second value : Bool}

theorem ParserSite.cell (p : ParserSite s tool) (hi : i ≤ 120) (small : n ≤ 8) :
    Area (ToolsArgs.slot s i) n := by
  have := p.slot hi
  have := p.low
  have := p.high
  exact .inr (by omega)

theorem Ledger.view (p : ParserSite s tool) (h : Ledger s tool st d t.external) :
    ObjView s t tool st d := by
  have l := h.mem p
  have := p.low
  have := p.high
  have := p.endPos
  have := p.pos h.size
  have := p.size
  have := h.size
  have := p.call
  refine ⟨l.code toolArgsFound,restore p.room p.mem p.target h.writes ?_,
    l.bytes h.input (.inl (by omega)),by omega,l.atSpace,?_,
    l.write (p.cell (by decide) (by decide)),?_,l.write (.inr (by omega)),
    l.read (p.cell (by decide) (by decide)),h.tag,
    l.read (p.cell (by decide) (by decide)),h.cur,
    l.read (p.cell (by decide) (by decide)),h.last,
    l.read (p.cell (by decide) (by decide)),fun eq => h.saveF (by omega),
    l.read (p.cell (by decide) (by decide)),fun eq => h.saveS (by omega),
    l.read (p.cell (by decide) (by decide)),fun eq => h.saveV (by omega),
    l.read (p.cell (by decide) (by decide)),fun eq => h.saveK (by omega),
    l.read (p.cell (by decide) (by decide)),fun eq => h.saveW (by omega),?_,
    fun _ => h.temp.source l (by unfold Area; decide)⟩
  · unfold ObjectArea; intros; omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact l.write (p.cell (by omega) (by decide))
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [p.first]; exact l.write (by unfold Area; decide)
    · rw [p.second]; exact l.write (by unfold Area; decide)
    · rw [p.val]; exact l.write (by unfold Area; decide)
  · intro eq
    refine ⟨?_,?_,?_⟩
    · rw [p.first]; exact (h.first (by omega)).source l (by unfold Area; decide)
    · rw [p.second]; exact (h.second (by omega)).source l (by unfold Area; decide)
    · rw [p.val]; exact (h.val (by omega)).source l (by unfold Area; decide)

theorem objectLayout (p : ParserSite s tool) : ObjectLayout s tool := by
  refine ⟨fun w => (ledger p w).view p,?_,?_,?_⟩
  · intro a d m pc value w f src dst
    have e := (ledger p w).stringSite p f src dst
    exact ⟨e.mem.code stringFound,pairLayout e⟩
  · intro a d m pc key target w f src shape clean kw
    have h := ledger p w
    have l := (p.enter f).live (h.mem p)
    refine ⟨l.code strcmpFound,libLayout (p.child f) l (h.target p f) strcmpFound,?_⟩
    intro t eq
    have h' : Ledger s tool 10 d t.external := eq.symm ▸ h.aux p (p.spill f)
    have mem := h'.mem p
    exact ⟨⟨by rw [src,← shape]; exact h'.temp.source mem (by unfold Area; decide),clean⟩,mem.keyword kw⟩
  · intro a d m second v w f shape clean
    exact pathLayout ((ledger p w).pathSite p f shape clean)

structure Call (s : CPU) (f : Frame) : Prop where
  mem : Loaded s.external
  low : 0x103ef0400 ≤ (stackPtr s).toNat
  high : (stackPtr s).toNat + 8 ≤ 0x103ff0000
  target : (stackTop s).toNat < memoryLimit Mem
  tag : (dword s 7).toNat = f.tag.toNat
  len : (dword s 2).toNat = f.body.length
  size : f.body.length ≤ argsMax
  body : Resident s.external (gpr s 6) f.body
  input : gpr s 6 = 0x10001c0d0
  first : gpr s 1 = 0x10002c0d0
  second : gpr s 8 = 0x100040220
  val : gpr s 9 = 0x100030210

variable {f : Frame}

theorem argsLayout (p : Call s f) : ArgsLayout s f := by
  have room : Room s := ⟨Nat.le_trans (by decide) p.low,p.high⟩
  refine ⟨textLayout room p.mem p.target p.body p.input p.size,?_⟩
  intro tool decoded _ _ _
  have eq := p.tag.trans (congrArg UInt8.toNat (decode_tag_eq decoded))
  refine objectLayout ⟨p.mem,p.low,p.high,p.target,?_,by rw [p.len]; exact p.size,
    p.input,p.first,p.second,p.val⟩
  apply BitVec.eq_of_toNat_eq
  rw [eq]; cases tool <;> rfl

theorem Call.decode (p : Call s f) (h : Binary.Site toolArgsCode s 0x440) :
    ∃ n, (∃ t, Steps s t n) ∧ ∀ t, Steps s t n →
      ObjectRet s t t.external (if (prepare f).isSome then 1 else 0) ∧
      (gpr t 0 = 1 ↔ ∃ a, ValidAction f a) ∧
      (∀ a, ValidAction f a → prepare f = some a ∧ OutputAt s t (outputs a)) :=
  toolArgs_matches_prepare f (argsLayout p) h p.tag p.len

end JobChannel.HTTPS.Agent.ToolsShared
