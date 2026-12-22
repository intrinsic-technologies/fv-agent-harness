import Kernel.Proofs.ProcessFilesWriteLeafMap
import Kernel.Proofs.RunServiceRamfsWriteSize

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (resized)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {x y : View} {s v : Addr} {i k : Nat} {m : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

theorem returnExact (safe : Away w K) (pc : y.pc = 0x20378f) (sp : y.regs[4] = s+16)
    (st : Stack s) (ax : y.regs[0] = v) (words : Words x s y.ram) (upper : Upper x y)
    (state : ColdGuardWrite.State w y.ram) (ch : Changed w s i x.ram y.ram) :
    Track w C K 8 y (fun z => ColdGuardWrite.Exit w x s i v z ∧ z.ram = y.ram) := by
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.restore
    pc sp st ax words upper)).weaken fun z post => ?_
  have eq := post.ram
  rw [← eq] at state ch post
  exact ⟨⟨ch,post,state⟩,eq⟩

theorem countExact (safe : Away w K) (pc : y.pc = 0x20378c) (h : CountRegs x s k y)
    (st : Stack s) (words : Words x s y.ram) (state : ColdGuardWrite.State w y.ram)
    (ch : Changed w s i x.ram y.ram) :
    Track w C K 9 y (fun z => ColdGuardWrite.Exit w x s i (bump k) z ∧ z.ram = y.ram) := by
  apply HighCert.ATrackTP.atPc pc
  tame_stepP ip20378c with [h.count]
  refine returnExact safe rfl ?_ st ?_ words ?_ state ch
  · simpa using h.sp
  · simp
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high

theorem extendExact (safe : Away w K) (a : Writer x s i) (fit : k ≤ x.regs[1].toNat)
    (h : SizeRegs x s i k m y) (pc : y.pc = 0x203789) (words : Words x s y.ram)
    (cur : Current w x s i m y.ram) :
    Track w C K 10 y (fun z => ColdGuardWrite.Exit w x s i (bump k) z ∧
      z.ram = memStore y.ram (inodeAddr i + 8) (x.regs[6] + bump k)) := by
  have room := a.room
  have bound : (x.regs[6]+bump k).toNat ≤ 0x800000 := by
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega
  have := inodeAddr_bounds a.hi
  have addr : (inodeAddr i + 8).toNat = (inodeAddr i).toNat+8 :=
    fieldAddr_toNat a.hi (c := 8) (by decide)
  refine metaStore64 (n := 9) safe (a := inodeAddr i + 8) (next := 0x20378c)
    ip203789 (tame_auto ip203789 rfl mxField_rfl) pc rfl ?_ h.bx (by omega) (by omega) ?_
  · direct_regs [h.ax]
  refine countExact safe rfl ⟨h.sp,h.count,h.upper⟩ a.stack ?_
    (cur.state.size a.hi a.ordinary _ bound) (cur.changed.trans (Changed.size a.hi _))
  have := a.stack.lo
  apply words.frame a.stack
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp _ _
  unfold Window at hp
  omega

theorem finishExact (safe : Away w K) (a : Writer x s i) (fit : k ≤ x.regs[1].toNat)
    (h : Ended w x s i k m y) :
    Track w C K (endCost m i x.regs[6] k) y (fun z =>
      ColdGuardWrite.Exit w x s i (endValue k) z ∧
      z.ram = resized y.ram i x.regs[6] k) := by
  have room := a.room
  have sum : (x.regs[6] + bump k).toNat = x.regs[6].toNat + k :=
    addr_sum _ _ (by omega)
  unfold endCost endValue resized
  rw [modelSize h.model a.hi]
  refine (fromStack safe (testCount h.regs h.pc)).bind ?_
  rintro t ⟨regs,mem,pc,ax⟩
  have loc := h.locals
  have cur := h.toCurrent
  rw [← mem] at loc cur
  by_cases zero : bump k = 0
  · have empty : k = 0 := by
      have n := congrArg BitVec.toNat zero
      rw [bump,addr_nat (by omega)] at n
      exact n
    have keep : k = 0 ∨ x.regs[6].toNat + k ≤ (inoSize m i).toNat := .inl empty
    rw [ite_eq_left zero,ite_eq_left zero,ite_eq_left keep,← mem]
    exact returnExact safe (pc.trans (ite_eq_left zero)) regs.sp a.stack ax loc.words
      regs.upper cur.state cur.changed
  have nz : k ≠ 0 := fun eq => zero (by rw [eq]; rfl)
  rw [ite_eq_right zero,ite_eq_right zero]
  refine (fromStack safe (testSize a regs (pc.trans (ite_eq_right zero)) loc cur.model)).bind ?_
  rintro z ⟨size,ram⟩
  rw [← ram] at cur loc
  by_cases small : (x.regs[6]+bump k).toNat ≤ (inoSize m i).toNat
  · have keep : k = 0 ∨ x.regs[6].toNat + k ≤ (inoSize m i).toNat := .inr (by omega)
    rw [ite_eq_left small,ite_eq_left keep,← mem,← ram]
    exact countExact safe (size.pc.trans (ite_eq_left small)) size.toCountRegs
      a.stack loc.words cur.state cur.changed
  have grow : ¬ (k = 0 ∨ x.regs[6].toNat + k ≤ (inoSize m i).toNat) := by omega
  rw [ite_eq_right small,ite_eq_right grow,← mem,← ram]
  exact extendExact safe a fit size (size.pc.trans (ite_eq_right small)) loc.words cur

theorem finishMap (safe : Away w K) (a : Writer x s i) (fit : k ≤ x.regs[1].toNat)
    (h : Ended w x s i k m y) :
    Track w C K (endCost m i x.regs[6] k) y (fun z =>
      ColdGuardWrite.Exit w x s i (endValue k) z ∧
      Frame Metadata (resized m i x.regs[6] k) z.ram) := by
  refine (finishExact safe a fit h).weaken fun z p => ⟨p.1,?_⟩
  rw [p.2]
  unfold resized
  rw [modelSize h.model a.hi]
  split
  · exact h.model
  · exact h.model.storeBoth _ _

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
