import Kernel.Proofs.ProcessRunKillEarly

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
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

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x u z : View}

structure KillAnswer (i : Fin 16) (x : View) (r : Addr) (v : View) : Prop extends AtSchedule v where
  words : AnswerWords i x r v.ram
  frame : Frame (outsideKill i) x.ram v.ram

theorem KillRoute.refused (src : KillRoute i x u) {n : Nat} {r : Addr}
    (check : ∀ y : View, y.pc = 0x201d97 → KillSetup u.regs u.ram y →
      SysTransition.History.Safe.Proof n y (Failed u.regs u.ram r)) :
    SysTransition.History.Safe.Proof (11 + (n + 9)) u (KillRefused u.regs u.ram r) := by
  obtain ⟨target,_,_,y,f,keep,mem⟩ := src
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  apply AvoidCert.atPc target
  refine AvoidCert.bind (kill_enter _ _ _ sp) ?_
  rintro w ⟨pc,_,h⟩
  refine AvoidCert.bind (check w pc h) ?_
  intro t failed
  apply kill_exit failed
  rw [mem,← f.spAt]
  exact f.toCaller.returnWord

variable [Kernel.Proofs.NetworkConfig]

theorem KillRoute.schedule (src : KillRoute i x u) (o : Origin s j i ip x) {r : Addr}
    (h : KillRefused u.regs u.ram r z) (hr : r = einval ∨ r = esrch) :
    SysTransition.History.Safe.Proof 14 z (KillAnswer i x r) := by
  obtain ⟨_,_,_,y,f,keep,mem⟩ := src
  have reply : Reply i z := ⟨h.pc,h.sp,
    h.bx.trans ((keep 3 (by decide) (by decide)).trans f.bx),
    h.stride.trans ((keep 15 (by decide) (by decide)).trans f.stride)⟩
  have fr : Frame (fun q => ¬ Window 0x123fee0 56 q) (SysTransition.pushed y) z.ram := by
    rw [h.mem,mem]
    exact killStack_frame _ _
  have outside : Frame (outsideKill i) x.ram z.ram :=
    fun p hp => (fr p hp.2).trans (f.afterPush.frame p hp.1)
  have role : Frame RoleBytes (s j).cpu.external z.ram :=
    (o.guards.trans (outside.mono fun _ hp => guard_outside_kill hp i)).mono fun _ hp => .inr hp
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
    (by rw [h.value]; rcases hr with rfl | rfl <;> decide)).weaken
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

theorem kill_answer_signal (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26)
    (bad : BadSignal x.regs[6]) :
    SysTransition.History.Safe.Proof 224 x (KillAnswer i x einval) := by
  apply AvoidCert.bind (k := 39) (kill_route o nr)
  intro u h
  exact (h.refused fun _ pc hs => kill_signal pc hs (by rw [h.sig]; exact bad)).bind (k := 14)
    fun _ denied => h.schedule o denied (.inl rfl)

theorem kill_answer_pid9 (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26)
    (nine : x.regs[6] = 9) (bad : BadPid x.regs[7]) :
    SysTransition.History.Safe.Proof 224 x (KillAnswer i x esrch) := by
  apply AvoidCert.bind (k := 39) (kill_route o nr)
  intro u h
  exact (h.refused fun _ pc hs => kill_pid9 pc hs (h.sig.trans nine)
    (by rw [h.pid]; exact bad)).bind (k := 14)
    fun _ denied => h.schedule o denied (.inr rfl)

theorem kill_answer_pid0 (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26)
    (zero : x.regs[6] = 0) (bad : BadPid x.regs[7]) :
    SysTransition.History.Safe.Proof 227 x (KillAnswer i x esrch) := by
  apply AvoidCert.bind (k := 42) (kill_route o nr)
  intro u h
  exact (h.refused fun _ pc hs => kill_pid0 pc hs (h.sig.trans zero)
    (by rw [h.pid]; exact bad)).bind (k := 14)
    fun _ denied => h.schedule o denied (.inr rfl)

end Kernel.Proofs.Direct.SlotModel.ProcessKill
