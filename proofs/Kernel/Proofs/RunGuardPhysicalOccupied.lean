import Kernel.Proofs.RunGuardPhysicalOrphanPlan

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr entryAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (state parent finish)
open Kernel.Proofs.KernelObjects.Proc (exitOff)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

inductive Allowed : Write → Prop
  | quiet : Allowed .none
  | detach (t : Fin 16) : Allowed (.store (fieldAddr t 696) 0#32)
  | release (t : Fin 16) : Allowed (.store (fieldAddr t 688) 0#64)
  | status (t : Fin 16) (code : BitVec 32) : Allowed (.store (fieldAddr t 720) code)

def Supported (m : Ram) (d : Write) : Prop :=
  Allowed d ∨ ∃ i, d = .store (fieldAddr i 688) 3#32 ∧ state m i ≠ 0

theorem Supported.allowed {m : Ram} {d : Write} (h : Supported m d) : Log.Allowed d := by
  rcases h with ordinary | ⟨i,rfl,_⟩
  · cases ordinary with
    | quiet => exact .quiet
    | detach t => exact .detach t
    | release t => exact .release t
    | status t code => exact .status t code
  exact .zombie i

inductive Code : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Code 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      OtherSite pc op → x.pc = pc → op.guard x →
      (∀ q, Supported x.ram (op.eval x q).write) →
      (∀ q, Code n ((op.eval x q).apply x) Q) → Code (n+1) x Q

theorem Code.issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : OtherSite pc op) (ip : x.pc = pc) (guard : op.guard x)
    (safe : ∀ q, Allowed (op.eval x q).write)
    (next : ∀ q, Code n ((op.eval x q).apply x) Q) : Code (n+1) x Q :=
  .step site ip guard (fun q => .inl (safe q)) next

theorem Code.bind {n k : Nat} {x : View} {Q R : View → Prop}
    (h : Code n x Q) (next : ∀ y, Q y → Code k y R) : Code (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g safe fun q => ih q next

theorem Code.physical {n : Nat} {x : View} {Q : View → Prop}
    (h : Code n x Q) : Physical.Code n x Q := by
  induction h with
  | done ok => exact .done ok
  | step site ip g safe _ ih => exact .issue site ip g (fun q => (safe q).allowed) ih

leaf_replay Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Log keeping
    Kernel.Proofs.Registry.PC.Journal.kept for
  Code.atPc Code.weaken Code.jcc Code.jump
  visit_test visit_parent visit_zombie visit_free visit_next visit_run scan_run
  finish_test finish_free entry_run

variable {x : View} {i : Fin 16} {code : BitVec 32}

theorem statusState (m : Ram) (i : Fin 16) (code : BitVec 32) :
    state (memStore m (fieldAddr i 720) code) i = state m i := by
  apply read_past
  unfold Separate
  rw [field_nat i (by decide),field_nat i (by decide)]
  omega

theorem finish_zombie (pc : x.pc = 0x201056) (bx : x.regs[3] = entryAddr i)
    (live : state x.ram i ≠ 0) :
    Code 2 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (fieldAddr i 688) 3#32) := by
  apply Code.atPc pc
  refine Code.step (markOther _ _ ip201056 rfl Registry.PC.Mx.unchanged rfl)
    rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_regs [FsRecovery.Fork.storeImm32,Form.storeImm32,bx,three32]
  · first | exact directWrite i (by decide) | exact slotWrite i (by decide)
  · exact .inr ⟨i,rfl,live⟩
  refine Code.jump (markOther _ _ ip201060 rfl Registry.PC.Mx.unchanged rfl)
    0x201077 (by decide +kernel) (by decide) rfl ?_
  exact .done ⟨rfl,rfl,rfl⟩

theorem finish_run (pc : x.pc = 0x201046) (bx : x.regs[3] = entryAddr i)
    (st : x.regs[14] = code.setWidth 64) (live : state x.ram i ≠ 0) :
    Code 5 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧ y.ram = finish x.ram i code) := by
  apply (finish_test pc bx st).bind (k := 2)
  rintro y ⟨yp,yr,ym⟩
  have yb : y.regs[3] = entryAddr i := by rw [yr]; exact bx
  by_cases root : parent (memStore x.ram (fieldAddr i 720) code) i = 0
  · rw [ite_eq_left root] at yp
    apply (finish_free yp yb).weaken
    rintro z ⟨zp,zr,zm⟩
    refine ⟨zp,zr.trans yr,?_⟩
    rw [zm,ym]
    simp only [finish]
    rw [ite_eq_left root]
  · rw [ite_eq_right root] at yp
    have alive : state y.ram i ≠ 0 := by
      rw [ym,statusState]
      exact live
    apply (finish_zombie yp yb alive).weaken
    rintro z ⟨zp,zr,zm⟩
    refine ⟨zp,zr.trans yr,?_⟩
    rw [zm,ym]
    simp only [finish]
    rw [ite_eq_right root]

theorem orphanScan (pc : x.pc = 0x200ff7) (bx : x.regs[3] = entryAddr i)
    (st : x.regs[14] = code.setWidth 64)
    (live : state x.ram i ≠ 0) (active : state x.ram i ≠ 3) :
    Code (2 + (ProcessRun.Orphan.scanCost i 16 x.ram + 5)) x (fun y =>
      y.pc = 0x201077 ∧ KeepsRegs [0,1,2] x.regs y.regs ∧
      y.ram = ProcessRun.Orphan.result x.ram i code) := by
  apply (entry_run pc).bind
  rintro y ⟨yp,ya,yk,yr⟩
  have yb : y.regs[3] = entryAddr i := (yk 3 (by decide) (by simp)).trans bx
  have ys : y.regs[14] = code.setWidth 64 := (yk 14 (by decide) (by simp)).trans st
  have go := scan_run (i := i) 15 (by decide) yp (by rw [ya]; rfl) yb
  rw [yr] at go
  apply go.bind
  rintro z ⟨zp,zk,zr⟩
  have zb : z.regs[3] = entryAddr i := (zk 3 (by decide) (by simp)).trans yb
  have zs : z.regs[14] = code.setWidth 64 := (zk 14 (by decide) (by simp)).trans ys
  have alive : state z.ram i ≠ 0 := by
    rw [zr,ProcessRun.Orphan.identity_state (ProcessRun.Orphan.scan_identity i 16 active)]
    exact live
  apply (finish_run zp zb zs alive).weaken
  rintro u ⟨up,ur,um⟩
  refine ⟨up,?_,?_⟩
  · rw [ur]
    exact (yk.mono (by simp)).trans zk
  · rw [um,zr]
    rfl

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
