import Kernel.Proofs.SysTransitionTokenTotal
import Kernel.Proofs.UserCopyTrackBulk
import Kernel.Proofs.SlotPhysTrack
import Kernel.Proofs.RandomRunIsolation

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w scope : InitialWorld} {n : Nat} {K : Addr → Prop} {J : Addr → UInt8 → Prop}
  {x y : View} {Q : View → Prop} {pc : Addr} {op : Form}

/-- The bulk copy lemma indexes its public-read check by a footprint. For the authorized reader
we need its instruction and caller checks only. Use an empty footprint for that parameter, never
for the machine RAM or the execution environment. -/
private theorem emptyFootprint (hw : valid w) :
    ∃ scope : InitialWorld, valid scope ∧ ∀ p, ¬ scope.inPayload 3 p := by
  let scope : InitialWorld :=
    { w with
      layout := c6iMetalLayout
      inodes := bootRamfsInodes c6iMetalLayout 0
      payload := fun _ => ByteArray.empty }
  have hs : valid scope := by
    refine ⟨?_,rfl,hw.2.2.1,0,by decide,rfl⟩
    refine ⟨c6iMetalLayout_valid,rfl,hw.1.nicMmioBaseValid,hw.1.serviceElfValid,
      hw.1.toolsElfValid,hw.1.controllerElfValid,?_,?_,?_,?_,?_⟩
    all_goals simp only [scope,PhysRange.disjoint] <;> decide
  refine ⟨scope,hs,fun p hit => ?_⟩
  have lo := ((payload_iff hs 3 p).mp hit).2
  have zero : bootSecretKeyLen scope = 0 := rfl
  omega

theorem Mark.stamp (h : Mark pc op) (ip : x.pc = pc) :
    StackCopy.TameC pc op x ∧ StackCopy.CopySite (CopyGuard.Entry 0) x := by
  have skip := h.skip
  simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at skip
  refine ⟨⟨⟨skip.1.1.1.1.1,fun s v => by rw [h.mx]; exact v⟩,.inl skip.1.1.1.2⟩,
    StackCopy.CopySite.other ip ?_⟩
  simp only [StackCopy.awayEntries,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨skip.1.1.1.1.2,skip.1.1.1.2⟩,skip.1.1.2⟩,skip.1.2⟩

abbrev Stamped (scope : InitialWorld) (K : Addr → Prop) (J : Addr → UInt8 → Prop) :=
  HighCert.ATrackUS (CopyGuard.Entry 0) scope ((0 : Fin 16) ≠ 0) K (fun _ => False) J

theorem Code.stamped (h : Code n x Q) (free : ∀ p, K p → ¬ StackCopy.KStack p) :
    Stamped scope K J n x Q := by
  induction h with
  | done q => exact .done q
  | issue site ip g st _ ih =>
    refine .issue site.site ip g ?_ (site.stamp ip) ih
    intro sample p v hit keep
    refine (st sample).2 p v hit ?_
    intro inside
    apply free p keep
    unfold Window at inside
    unfold StackCopy.KStack
    omega

theorem Log.user {p : Addr} {v : UInt8} (h : Log x p v) : RandomRun.UserWrite 0 p v := by
  obtain ⟨_,_,addr,_⟩ := h
  exact RandomRun.userWrite addr v

private theorem copyStamped (entry : Entry x) (src : Source x.ram) (hs : valid scope)
    (empty : ∀ p, ¬ scope.inPayload 3 p) (free : ∀ p, K p → ¬ StackCopy.KStack p)
    (low : ∀ p, K p → p.toNat < 2^32) (logged : ∀ p v, Log x p v → J p v) :
    ∃ n, ∀ {y}, Copy x y → Stamped scope K J n y (BodyResult x y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyOutUS (P := CopyGuard.Entry 0)
    hs x.ram 0 x.regs[6] (size x.ram)
  refine ⟨n+1,?_⟩
  intro y c
  refine run (q := 0x100000000) (c.request entry src) (fun _ _ => c.buffers src)
    (fun _ _ p v l => logged p v (c.log src l)) id (fun h => (h rfl).elim)
    free low ?_ (fun _ _ _ _ => empty _) ?_ (c.guarded entry src)
  · intro j lt hp
    have fit := src.fit
    have addr : (0x100000000 + bump j).toNat = 0x100000000 + j :=
      addr_sum _ _ (by change 0x100000000 + j < _; omega)
    have := low _ hp
    omega
  · rw [c.pinned src.base]
    unfold StackCopy.RxOutAt
    decide

theorem totalStamped (hw : valid w) (entry : Entry x) (sys : System x.ram)
    (free : ∀ p, K p → ¬ StackCopy.KStack p) (low : ∀ p, K p → p.toNat < 2^32)
    (logged : ∀ p v, Log x p v → J p v) :
    ∃ scope n, Stamped scope K J n x (Outcome x) := by
  by_cases ok : Valid x.ram
  case neg => exact ⟨w,_,Code.stamped (rejected entry ok) free⟩
  obtain ⟨scope,hs,empty⟩ := emptyFootprint hw
  obtain ⟨n,body⟩ := copyStamped entry (sys.source ok.2.2.1) hs empty free low logged
  let k := if access x = 0 then 5 else 4
  refine ⟨scope,21+(n+k),?_⟩
  have start := ready entry ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  refine HighCert.ATrackUS.bind (k := n+k) (Code.stamped start free) ?_
  intro y c
  exact (body c).bind (k := k) fun _ r => Code.stamped (resume entry sys ok c r) free

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
