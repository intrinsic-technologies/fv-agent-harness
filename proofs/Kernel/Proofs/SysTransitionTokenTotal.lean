import Kernel.Proofs.SysTransitionTokenOrigin
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.KernelTables.DispatchContract

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.PageTable
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x y z : View} {m r : Ram} {dst : Addr}

/-- The pinned mapping and backing suffice for arbitrary inode fields and arbitrary user addresses. -/
structure System (m : Ram) : Prop where
  base : pool m = 0x100000000
  layout : Direct.UserMap.LayoutWords m
  tree : UserState.Tree m 0
  backed : UserRun.SlotBacked m 0
  poolBacked : Direct.HighCopy.PoolBacked m

theorem System.source (s : System m) (fit : (size m).toNat ≤ 1024) : Source m := by
  refine ⟨s.base,fit,s.layout,s.tree,s.backed,?_⟩
  intro j lt
  apply s.poolBacked
  change 0x100000000 ≤ (0x100000000 + bump j).toNat ∧
    (0x100000000 + bump j).toNat < 0x100000000 + 43 * 2^30
  have pa : (0x100000000 + bump j).toNat = 0x100000000 + j :=
    addr_sum _ _ (by change 0x100000000 + j < _; omega)
  omega

def Valid (m : Ram) : Prop := inode m = 3 ∧ size m ≠ 0 ∧ (size m).toNat ≤ 1024 ∧ block m = 1

instance (m : Ram) : Decidable (Valid m) := by unfold Valid; infer_instance

noncomputable def value (x : View) : Addr :=
  if inode x.ram = 3 then
    if size x.ram = 0 then missing
    else if 1024 < (size x.ram).toNat then invalid
    else if block x.ram = 1 then answer x else invalid
  else missing

structure Outcome (x z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = Token.value x
  bp : z.regs[5] = x.regs[5]
  bx : z.regs[3] = x.regs[3]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  frame : Frame Preserved x.ram z.ram
  copied : Valid x.ram → Complete x z
  rejected : ¬ Valid x.ram → z.ram = x.ram

theorem Outcome.nonblocking (h : Outcome x z) : z.regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  rw [h.value,Token.value]
  split
  case isFalse => decide
  split
  case isTrue => decide
  split
  case isTrue => decide
  case isFalse large =>
    split
    case isFalse => decide
    unfold answer
    split
    · intro eq
      rw [eq] at large
      exact large (by decide)
    · rename_i bad
      have fault := (Direct.UserCopy.Access.result_cases x.ram true 0 x.regs[6] (size x.ram)).resolve_left bad
      unfold access
      rw [fault]
      decide

theorem Complete.outcome (h : Complete x z) (ok : Valid x.ram) : Outcome x z := by
  refine ⟨h.pc,h.sp,?_,h.bp,h.bx,h.r12,h.r13,h.r14,h.r15,h.frame,fun _ => h,
    fun bad => (bad ok).elim⟩
  rw [h.value,Token.value,ite_eq_left ok.1,ite_eq_right ok.2.1,
    ite_eq_right (Nat.not_lt.mpr ok.2.2.1),ite_eq_left ok.2.2.2]

theorem ErrorReturn.outcome (h : ErrorReturn x (Token.value x) z) (bad : ¬ Valid x.ram) :
    Outcome x z := by
  refine ⟨h.pc,h.sp,h.value,h.keep 5 (by decide) (by decide),h.keep 3 (by decide) (by decide),
    h.keep 12 (by decide) (by decide),h.keep 13 (by decide) (by decide),
    h.keep 14 (by decide) (by decide),h.keep 15 (by decide) (by decide),?_,
    fun ok => (bad ok).elim,fun _ => h.mem⟩
  rw [h.mem]
  exact .refl _

theorem rejected (entry : Entry x) (bad : ¬ Valid x.ram) :
    Code (cost x.ram) x (Outcome x) := by
  have path : Code (cost x.ram) x (ErrorReturn x (value x)) := by
    have c := prepare entry
    unfold result at c
    unfold value
    by_cases id : inode x.ram = 3
    case neg => rw [ite_eq_right id] at c ⊢; exact c
    rw [ite_eq_left id] at c ⊢
    by_cases empty : size x.ram = 0
    · rw [ite_eq_left empty] at c ⊢; exact c
    rw [ite_eq_right empty] at c ⊢
    by_cases large : 1024 < (size x.ram).toNat
    · rw [ite_eq_left large] at c ⊢; exact c
    have miss : block x.ram ≠ 1 := fun h => bad ⟨id,empty,Nat.le_of_not_lt large,h⟩
    rw [ite_eq_right large,ite_eq_right miss] at c ⊢
    exact c
  exact path.weaken fun _ h => h.outcome bad

theorem resume (entry : Entry x) (sys : System x.ram) (ok : Valid x.ram)
    (c : Copy x y) (r : BodyResult x y z) :
    Code (if access x = 0 then 5 else 4) z (Outcome x) := by
  have tail := finish (after entry c r)
  rw [bodyAccess c r,bodySize c r] at tail
  exact tail.weaken fun _ ret => (returned entry (sys.source ok.2.2.1) c r ret).outcome ok

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
