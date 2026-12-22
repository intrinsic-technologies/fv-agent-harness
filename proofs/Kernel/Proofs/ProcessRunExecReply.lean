import Kernel.Proofs.ProcessRunExecGuard

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh AtSchedule AnswerWords OutsideCall
  GuardBytes stateCell state_field raxCell rax_nat answer_write Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x u y z v : View}

def outsideExec (i : Fin 16) (p : Addr) : Prop := OutsideCall i p ∧ ¬ Window 0x123fee8 48 p

theorem guard_outside_exec {p : Addr} (hp : GuardBytes p) (i : Fin 16) : outsideExec i p := by
  refine ⟨hp.outside i,?_⟩
  rcases hp with cur | ⟨_,role⟩ <;> unfold Window at * <;> omega

structure ExecAnswer (i : Fin 16) (x v : View) : Prop extends AtSchedule v where
  words : AnswerWords i x 0xfffffffffffffff3 v.ram
  frame : Frame (outsideExec i) x.ram v.ram

variable [Kernel.Proofs.NetworkConfig]

theorem ExecRoute.reject (src : ExecRoute i x u) (o : Origin s j i ip x)
    (closed : field (s j) i lm.procFsCapOff = 0) :
    SysTransition.History.Safe.Proof 20 u (ExecRefused u.regs u.ram) := by
  apply AvoidCert.bind (k := 10) (exec_branch src o)
  rintro z ⟨pc,h⟩
  rw [ite_eq_left closed] at pc
  apply exec_refused pc h
  obtain ⟨y,f,_,mem⟩ := src.fresh
  rw [mem,← f.spAt]
  exact f.toCaller.returnWord

theorem ExecRoute.schedule (src : ExecRoute i x u) (o : Origin s j i ip x)
    (h : ExecRefused u.regs u.ram z) :
    SysTransition.History.Safe.Proof 14 z (ExecAnswer i x) := by
  obtain ⟨y,f,keep,mem⟩ := src.fresh
  have reply : Reply i z := ⟨h.pc,h.sp,
    h.bx.trans ((keep 3 (by decide) (by decide)).trans f.bx),
    h.stride.trans ((keep 15 (by decide) (by decide)).trans f.stride)⟩
  have fr : Frame (fun q => ¬ Window 0x123fee8 48 q) (SysTransition.pushed y) z.ram := by
    rw [h.mem,mem]
    exact execStack_frame _ _
  have outside : Frame (outsideExec i) x.ram z.ram :=
    fun p hp => (fr p hp.2).trans (f.afterPush.frame p hp.1)
  have role : Frame RoleBytes (s j).cpu.external z.ram :=
    (o.guards.trans (outside.mono fun _ hp => guard_outside_exec hp i)).mono fun _ hp => .inr hp
  have state : memLoad z.ram (stateCell i) 32 = 1 := by
    rw [state_field]
    exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))
  have ret : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    refine (fr.load (a := 0x123ff48) (n := 64) ?_).trans f.afterPush.ret.read
    unfold Inside Window
    simp only [BitVec.reduceToNat]
    exact ⟨by decide,by decide,fun _ _ _ => by omega⟩
  apply (SysTransition.History.Safe.Reply.nonblocking reply ret state
    (by rw [h.value]; decide)).weaken
  rintro v ⟨sched,eq⟩
  rw [h.value] at eq
  refine ⟨sched,?_,?_⟩
  · rw [eq]
    apply answer_write
    intro t ht
    apply (f.afterPush.words t ht).frame fr
    intro q hq
    have tf := procTF_nat i
    have atT : (cell (procTF i) t).toNat = (procTF i).toNat + 8*t := addr_sum _ _ (by omega)
    unfold Window
    rw [addr_sum _ _ (by omega)]
    omega
  · rw [eq]
    have ra := rax_nat i
    refine Frame.afterWrite _ _ _ outside (by omega) ?_
    intro p hp lo hi
    apply hp.1.1
    unfold Window
    rw [procTF_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
