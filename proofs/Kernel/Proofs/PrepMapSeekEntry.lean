import Kernel.Proofs.PrepMapSeekChoice
import Kernel.Proofs.PrepQuietReadSecureOrigin
import Kernel.Proofs.SysTransitionRefusal
import Kernel.Proofs.PrepQuietReadSecureStart

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (stackTF procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes field_load role_inside)
open Kernel.Proofs.Direct.FsRun (TableBytes Balanced)
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh OutsideCall GuardBytes AtDispatchEntry
  stateCell state_field trapWord)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

variable {i : Fin 16} {s : TraceStates} {j k : Nat} {ip p : Addr}
  {x y z u : View} {b c : PlatformState} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule}

theorem route (call : SysTransition.Caller i ip y) (nr : SysTransition.number y = 6) :
    Cert 23 y (SysTransition.Handler y 6 ip) := by
  have path : SysTransition.Route 0x2082af 0x2083f8 (SysTransition.number y) 12 :=
    nr.symm ▸ SysTransition.routeLseek
  refine Cert.bind (m := 2) (SysTransition.select call (by rw [nr]; decide) path) ?_
  intro z arg
  exact SysTransition.call_handler (n := 6) call arg.toArgs
    (fun h => False.elim ((by decide : (6 : Addr) ≠ 19) (nr.symm.trans h))) (by decide) arg.pc

def preserved (i : Fin 16) (p : Addr) := Inputs p ∧ OutsideCall i p

theorem onTables (i : Fin 16) (h : BootPT.area p) : preserved i p := by
  refine ⟨Direct.Inputs.tables h,?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold BootPT.area at h
  omega

theorem onReads (i : Fin 16) (h : ReadByte p) : preserved i p := by
  refine ⟨h.input,?_⟩
  rcases h with field|row
  · exact SysRead.Secure.table_outside i field
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega

theorem onGuards (i : Fin 16) (h : GuardBytes p) : preserved i p :=
  ⟨h.input,h.outside i⟩

def request (i : Fin 16) (x : View) := choose x.ram i x.regs[7] x.regs[6] x.regs[2]

structure Entry (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x202b30
  sp : y.regs[4] = 0x123ff18
  proc : y.regs[7] = Transport.proc .pinned i
  fd : y.regs[6] = x.regs[7]
  delta : y.regs[2] = x.regs[6]
  whence : y.regs[1] = x.regs[2]
  bx : y.regs[3] = stackTF
  stride : y.regs[15] = Schedule.stride i
  ret : memLoad y.ram 0x123ff18 64 = 0x200cae
  top : memLoad y.ram 0x123ff48 64 = 0x2070b2
  number : x.regs[0] = 6
  state : memLoad y.ram (stateCell i) 32 = 1
  words : ∀ t, t < 22 → WordAt y.ram (cell (procTF i) t) (trapWord x.regs t)
  frame : Frame (preserved i) x.ram y.ram

variable [Kernel.Proofs.NetworkConfig]

theorem enter (o : Origin s j i ip x) (nr : regRax (s j).cpu = 6)
    (f : Fresh i x y) (h : SysTransition.Handler y 6 0x200cae z) : Entry i x z := by
  have sp := (h.keep 4 (by decide) (by decide)).trans f.spAt
  have ret := h.word
  rw [sp] at ret
  obtain ⟨_,fd,delta,whence,_⟩ := h.args 0
  obtain ⟨num,di,si,dx,_⟩ := f.arguments
  have fr : Frame SysRead.Secure.dispatchBytes y.ram z.ram := by
    rw [h.mem]
    exact SysRead.Secure.dispatchFrame f
  have same : Frame (preserved i) x.ram z.ram := by
    refine (f.frame.mono (Q := preserved i) fun _ hp => hp.2).trans (fr.mono ?_)
    intro p hp
    exact ⟨hp.1,fun hit => hp.2.2.1 (by unfold Window at hit ⊢; omega)⟩
  refine ⟨h.pc,sp,(h.keep 7 (by decide) (by decide)).trans f.proc,
    Eq.trans fd di,Eq.trans delta si,Eq.trans whence dx,
    (h.keep 3 (by decide) (by decide)).trans f.bx,
    (h.keep 15 (by decide) (by decide)).trans f.stride,ret,?_,
    num.symm.trans ((f.user _ o.regs).1.trans nr),?_,?_,same⟩
  · rw [h.mem,SysTransition.pushed,f.spAt]
    exact (read_past _ _ _ _ _ (by decide)).trans f.ret.read
  · rw [state_field]
    have guards := o.guards.trans (same.mono fun _ => onGuards i)
    have roles := guards.mono (Q := RoleBytes) fun _ hp => .inr hp
    exact (roles.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))
  · apply SysRead.Secure.process_words f
    apply fr.mono
    intro p hp
    unfold SysRead.Secure.procBytes at hp
    exact SysRead.Secure.dispatch_records ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.SlotModel.SysSeek
