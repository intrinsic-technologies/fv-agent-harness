import Kernel.Proofs.SysTransitionPidContext
import Kernel.Proofs.ScheduleRunSource
import Kernel.Proofs.ScheduleRunSanitize

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field field_load)
open Kernel.Proofs.Direct.Schedule (stackTF procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes ParkedBytes Restored Popped flagsRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k n t : Nat} {b c d : PlatformState} {i v : Fin 16} {ip ret entry sp : Addr}
  {x y z : View} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem heldOther (restore : Restored v ret x y) (ne : v ≠ i) :
    Frame (HeldBytes i) x.ram y.ram := by
  apply restore.frame.mono
  intro p hp
  have diff : v.val ≠ i.val := fun h => ne (Fin.ext h)
  have off := hp.offStack
  unfold Schedule.OutsideRestore OutsideTF Window stackTF
  rw [Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  rcases hp with pt | inside
  · unfold BootPT.area at pt
    omega
  · unfold Window at inside
    rw [procTF_nat] at inside
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem heldIret (pop : Popped (flagsRam m) z) (i : Fin 16) :
    Frame (HeldBytes i) m z.ram := by
  rw [pop.ram]
  unfold flagsRam
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  have off := hp.offStack
  simp only [BitVec.reduceToNat] at lo hi
  omega

structure PidPending (s : TraceStates) (j : Nat) (i v : Fin 16)
    (d a : PlatformState) : Prop where
  other : v ≠ i
  active : UserRun.Source v a
  held : Frame (HeldBytes i) d.cpu.external a.cpu.external
  run : field a i lm.procStateOff = 1
  pid : field a i lm.procPidOff = field (s j) i lm.procPidOff
  words : AnswerWords i (view (s (j+1))) (pidValue (s j) i) a.cpu.external

theorem Queued.pendingPid {s : TraceStates} (p : Queued w e s j i (pidValue (s j) i) d)
    (ne : v ≠ i) (user : UserRun.Source v c)
    (fr : Frame (HeldBytes i) d.cpu.external c.cpu.external) :
    PidPending s j i v d c := by
  have fields := fr.mono (Q := ParkedBytes i) fun _ hp => HeldBytes.ofParked hp
  refine ⟨ne,user,fr,?_,?_,Schedule.held_answer fr p.answer.words⟩
  · exact UInt32.toBitVec_inj.mp ((field_load c i (off := 688) (by decide)).symm.trans
      ((fields.load (n := 32) (ParkedBytes.state i)).trans
        (p.runWord ((p.state i).symm.trans p.runnable))))
  · exact UInt32.toBitVec_inj.mp ((field_load c i (off := 692) (by decide)).symm.trans
      ((fields.load (n := 32) (ParkedBytes.processId i)).trans
        ((field_load d i (off := 692) (by decide)).trans
          (congrArg UInt32.toBitVec (p.pid i)))))

theorem Queued.pidAfterIret {s : TraceStates} (p : Queued w e s j i (pidValue (s j) i) d)
    (ne : v ≠ i) (fr : Frame (HeldBytes i) d.cpu.external x.ram)
    (restore : Restored v ret x y) (pop : Popped (flagsRam y.ram) z)
    (out : Direct.Schedule.UserReturn.Entered v z entry sp c) :
    PidPending s j i v d c := by
  apply p.pendingPid ne out.source
  exact ((fr.trans (heldOther restore ne)).trans (heldIret pop i)).trans
    (out.frame.mono fun _ hp => hp.input)

omit [Kernel.Proofs.NetworkConfig] in
theorem PidPending.firstReply {s : TraceStates} (p : PidPending s j 0 1 d c)
    (pid : field (s j) 0 lm.procPidOff = 1) :
    field c 0 lm.procPidOff = 1 ∧ memLoad c.cpu.external (procTF 0 + 112) 64 = 1 :=
  ⟨p.pid.trans pid,p.words.result.read.trans (congrArg (fun x : UInt32 => x.toBitVec.setWidth 64) pid)⟩

theorem Queued.firstSwitch {s : TraceStates} (q : Queued w e s j 0 (pidValue (s j) 0) d)
    (pid : field (s j) 0 lm.procPidOff = 1)
    (ctx : RoleLoader.Context (s j).cpu.external 1 entry sp)
    (caller : Frame (HeldBytes 0) d.cpu.external x.ram)
    (next : Frame (HeldBytes 1) d.cpu.external x.ram)
    (restore : Restored 1 0x2070b2 x y) (pop : Popped (flagsRam y.ram) z)
    (out : Direct.Schedule.UserReturn.Entered 1 z entry sp c) :
    PidPending s j 0 1 d c ∧ memLoad c.cpu.external (procTF 0 + 112) 64 = 1 ∧
    c.cpu.GPR[0] = 0 ∧ c.cpu.RIP = entry ∧ c.cpu.GPR[4] = sp := by
  have pending := q.pidAfterIret (by decide) caller restore pop out
  have words := q.context (by decide : (1 : Fin 16) ≠ 0) ctx
  have addr := (ParkedBytes.rax 1).mono (Q := HeldBytes 1) fun _ hp => HeldBytes.ofParked hp
  refine ⟨pending,(pending.firstReply pid).2,?_,out.pc,out.rsp⟩
  rw [out.rax,restore.pop_rax pop,next.load (n := 64) addr]
  exact words.words 14 (by decide)

end Kernel.Proofs.Direct.SlotModel.SysTransition
