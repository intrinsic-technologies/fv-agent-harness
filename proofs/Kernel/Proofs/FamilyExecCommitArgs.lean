import Kernel.Proofs.FamilyExecCommitVectorFrame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Direct.RoleLoader (StackRegs)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {x : View} {i : Fin 16} {m : Ram} {ptr : Addr} {argc envc total k : Nat}

structure ExecVecRegs (i : Fin 16) (ptr : Addr) (x : View) : Prop
    extends StackRegs i 0x123fe40 x where
  ptrEq : x.regs[14] = ptr

structure ExecCounts (i : Fin 16) (ptr : Addr) (m : Ram) (argc total : Nat) (x : View) : Prop
    extends ExecVecRegs i ptr x where
  frame : Frame ExecStackLocal m x.ram
  count : x.regs[0] = bump argc
  sumEq : x.regs[2] = bump total

structure ExecArgLoop (i : Fin 16) (ptr : Addr) (m : Ram) (argc total k : Nat) (x : View) : Prop
    extends ExecCounts i ptr m argc total x where
  pc : x.pc = if k = argc then 0x2018ca else 0x2018b0
  cursor : x.regs[6] = bump (8*k)
  size : x.regs[1] = bump (8*argc)

structure ExecArgEnd (i : Fin 16) (ptr : Addr) (m : Ram) (argc total : Nat) (x : View) : Prop
    extends ExecCounts i ptr m argc total x where
  pc : x.pc = 0x2018d4
  term : x.regs[1] = bump (argc+1)

theorem execVecNarrow (k : Nat) : (bump k).setWidth 32 = BitVec.ofNat 32 k := by
  unfold bump
  rw [BitVec.setWidth_ofNat_of_le (by decide)]

theorem execVecWide (h : k ≤ 40) : (BitVec.ofNat 32 k).setWidth 64 = bump k := by
  rw [← execVecNarrow]
  apply BitVec.setWidth_setWidth_eq_self
  change (bump k).toNat < 2^32
  rw [bump,addr_nat (by omega)]
  omega

theorem execVectorCount (pc : x.pc = 0x201881) (regs : ExecVecRegs i ptr x)
    (a : memLoad x.ram 0x210b10 32 = BitVec.ofNat 32 argc)
    (e : memLoad x.ram 0x210b14 32 = BitVec.ofNat 32 envc) (bound : argc + envc ≤ 32) :
    PhysicalJournal.Cert 6 x (fun y => ExecCounts i ptr x.ram argc (argc+envc) y ∧
      y.pc = if argc = 0 then 0x2018cf else 0x20189b) := by
  have cell : ExecVectorCell 0x211c20 := ⟨by decide,by decide⟩
  have av := execVecWide (k := argc) (by omega)
  have sum : (BitVec.ofNat 32 envc + BitVec.ofNat 32 argc).setWidth 64 = bump (argc+envc) := by
    rw [← BitVec.ofNat_add,Nat.add_comm envc,execVecWide (by omega)]
  have eq : bump argc = 0#64 ↔ argc = 0 := by
    rw [bump,addr_eq,addr_nat (by omega)]
    rfl
  have count : (memLoad x.ram 0x210b10 32).setWidth 64 = bump argc := by rw [a,av]
  have total : (memLoad x.ram 0x210b14 32 + memLoad x.ram 0x210b10 32).setWidth 64 =
      bump (argc+envc) := by rw [a,e,sum]
  have br (f : Bool) : (if condHolds 4 (testSpec f ((memLoad x.ram 0x210b10 32).setWidth 64)
      ((memLoad x.ram 0x210b10 32).setWidth 64)) then 0x2018cf#64 else 0x20189b#64) =
      if argc = 0 then 0x2018cf#64 else 0x20189b#64 := by
    rw [count,Direct.Form.test_equal]
    simp [eq]
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201881 rfl unchanged rfl) with []
  · slot_guard []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201887 rfl unchanged rfl) with []
  · slot_guard []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20188d rfl unchanged rfl)
    with [Direct.Form.add32,Direct.PrepMap.add32]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20188f rfl unchanged rfl) with []
  · exact cell.inside
  · exact cell.avoid _
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201896 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip201899 rfl unchanged rfl)
    0x2018cf 0x20189b (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  exact ⟨⟨⟨⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    by simpa using regs.ptrEq⟩,cell.store _ (fun _ _ => rfl),
    by simp; exact count,by simp; exact total⟩,br _⟩

theorem execArgStart (h : ExecCounts i ptr m argc total x) (pc : x.pc = 0x20189b)
    (pos : 0 < argc) (bound : argc ≤ 32) :
    PhysicalJournal.Cert 3 x (ExecArgLoop i ptr m argc total 0) := by
  have scale := execVectorScale (k := argc) (by omega)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20189b rfl unchanged rfl) with [h.count,scale]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018a3 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018a5 rfl unchanged rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  exact ⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptrEq⟩,h.frame,by simpa using h.count,by simpa using h.sumEq⟩,
    by simp [Nat.ne_of_lt pos],by simp [bump],by simp⟩

theorem execArgStep (lt : k < argc) (bound : argc ≤ 32)
    (h : ExecArgLoop i ptr m argc total k x) :
    PhysicalJournal.Cert 6 x (ExecArgLoop i ptr m argc total (k+1)) := by
  have pc : x.pc = 0x2018b0 := by rw [h.pc,ite_eq_right (Nat.ne_of_lt lt)]
  have cell := execArgCell (k := k) (by omega)
  have eq : bump (8*argc) = bump (8*(k+1)) ↔ k+1 = argc := by
    rw [bump,bump,addr_eq,addr_nat (by omega),addr_nat (by omega)]
    omega
  have branch : (if condHolds 5 (cmpSpec (bump (8*argc)) (bump (8*(k+1))))
      then 0x2018b0#64 else 0x2018ca#64) =
        if k+1 = argc then 0x2018ca#64 else 0x2018b0#64 := by
    rw [neq_branch]
    by_cases he : k+1 = argc
    · simp [he]
    · simp [mt eq.mp he,he]
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018b0 rfl unchanged rfl) with [h.cursor]
  · exact execOffsetRead (by omega)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018b7 rfl unchanged rfl) with [h.ptrEq]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018ba rfl unchanged rfl) with [h.cursor]
  · exact cell.inside
  · exact cell.avoid _
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018c1 rfl unchanged rfl)
    with [h.cursor,execVectorNext]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018c5 rfl unchanged rfl) with [h.size]
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip2018c8 rfl unchanged rfl)
    0x2018b0 0x2018ca (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  exact ⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptrEq⟩,cell.store _ h.frame,by simpa using h.count,by simpa using h.sumEq⟩,
    branch,by simp,by simpa using h.size⟩

theorem execArgFinish (h : ExecArgLoop i ptr m argc total argc x) (bound : argc ≤ 32) :
    PhysicalJournal.Cert 2 x (ExecArgEnd i ptr m argc total) := by
  have pc : x.pc = 0x2018ca := by simp [h.pc]
  have wide := execVecWide (k := argc+1) (by omega)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018ca rfl unchanged rfl)
    with [Direct.Form.lea32,Direct.PrepMap.lea32,leaSpec,h.count,bump_next,execVecNarrow,wide]
  refine AvoidCert.jump (markOther _ _ SlotModel.RoleLoader.ip2018cd rfl unchanged rfl)
    0x2018d4 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptrEq⟩,h.frame,by simpa using h.count,by simpa using h.sumEq⟩,
    rfl,by simp⟩

theorem execArgEmpty (h : ExecCounts i ptr m 0 total x) (pc : x.pc = 0x2018cf) :
    PhysicalJournal.Cert 1 x (ExecArgEnd i ptr m 0 total) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018cf rfl unchanged rfl) with []
  apply AvoidCert.done
  exact ⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptrEq⟩,h.frame,by simpa using h.count,by simpa using h.sumEq⟩,
    rfl,by simp [bump]⟩

def execArgCost (argc : Nat) := 6 + if argc = 0 then 1 else 3 + (6*argc + 2)

theorem execArgs (pc : x.pc = 0x201881) (regs : ExecVecRegs i ptr x)
    (a : memLoad x.ram 0x210b10 32 = BitVec.ofNat 32 argc)
    (e : memLoad x.ram 0x210b14 32 = BitVec.ofNat 32 envc) (bound : argc + envc ≤ 32) :
    PhysicalJournal.Cert (execArgCost argc) x (ExecArgEnd i ptr x.ram argc (argc+envc)) := by
  unfold execArgCost
  refine AvoidCert.bind (execVectorCount pc regs a e bound) ?_
  rintro y ⟨counts,ip⟩
  by_cases zero : argc = 0
  · subst argc
    rw [ite_eq_left rfl] at ip ⊢
    exact execArgEmpty counts ip
  rw [ite_eq_right zero] at ip ⊢
  refine AvoidCert.bind (execArgStart counts ip (by omega) (by omega)) ?_
  intro z first
  have loop : PhysicalJournal.Cert (6*argc) z (ExecArgLoop i ptr x.ram argc (argc+envc) argc) :=
    AvoidCert.iterate (i := 0) (limit := argc) (cost := 6) (ExecArgLoop i ptr x.ram argc (argc+envc))
      (fun lt h => execArgStep lt (by omega) h) argc (Nat.zero_add _) first
  exact AvoidCert.bind loop (fun _ h => execArgFinish h (by omega))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
