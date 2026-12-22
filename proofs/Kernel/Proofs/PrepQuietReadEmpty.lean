import Kernel.Proofs.PrepQuietReadPipe

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (delta base base_delta)

def writers (m : Ram) (p : Fin 16) := memLoad m (base p + 8) 32
def emptyResult (m : Ram) (p : Fin 16) : Addr :=
  if writers m p = 0 then 0 else 0x4000000000000000

variable {s ret : Addr} {x y : View} {p : Fin 16}

theorem writer_addr (p : Fin 16) : delta p + 0x212968#64 = base p + 8 := by
  rw [base_delta,BitVec.add_comm 0x212960,BitVec.add_assoc]
  rfl

theorem writer_area (p : Fin 16) : Inside Inputs (base p + 8) 4 := by
  have addr : (base p).toNat = 0x212960 + 0x1018*p.val := Direct.FsRun.pipe_nat p.isLt
  have area : Inside Workspace (base p) 24 :=
    ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  exact (area.sub 8 4 (by decide)).mono fun _ => Workspace.input

theorem marker (w : BitVec 32) :
    (mergeGPR 8 (setccSpec (condHolds 5 (cmpSpec w 0))) 0 <<< 62) =
      if w = 0 then (0 : Addr) else 0x4000000000000000 := by
  rw [neq_branch]
  by_cases eq : w = 0
  · rw [ite_eq_left eq,eq]; decide
  · rw [ite_eq_right eq,beq_eq_false_iff_ne.mpr eq]; decide

theorem empty_tail (pc : y.pc = 0x202704) (pipe : y.regs[13] = delta p) :
    Cert 5 y (Tail y (emptyResult y.ram p)) := by
  have shift (old : StatusFlags) (of af : Bool) (c : Nat) (v : Addr) :
      (shlSpec old of af c v).1 = v <<< c := rfl
  apply Cert.atPc pc
  slot_step ip202704 with []
  slot_step DwordCompare.ip202706 with [Direct.DwordCompare.imm8X,Direct.DwordCompare.loadFlags,
    pipe,writer_addr]
  · exact writer_area p
  slot_step ip20270e with [PrepCert.Form.setByte,Direct.PrepParams.byteWrite,
    StatusFlags.ofRFLAGS_store]
  slot_step ip202711 with [shift]
  refine Cert.jump ip202715 0x202686 (by decide +kernel) (by decide) rfl ?_
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp
  · simp only [Vector.getElem_set_self]
    exact marker (writers y.ram p)

theorem Probe.empty (a : Probe s x p y) (h : Caller s ret x) (st : Stack s)
    (zero : available x.ram p = 0) :
    Cert 13 y (fun z => Returned s ret (emptyResult x.ram p) x z ∧ z.ram = spill s x) := by
  have w : writers y.ram p = writers x.ram p := by
    rw [a.mem]
    exact h.pipe_field st p 8 (by decide)
  have v : emptyResult y.ram p = emptyResult x.ram p := by
    rw [emptyResult,emptyResult,w]
  rw [← v]
  exact early h a.sp a.mem (empty_tail (a.pc.trans (ite_eq_left zero)) a.pipe)

end Kernel.Proofs.Direct.SlotModel.SysRead
