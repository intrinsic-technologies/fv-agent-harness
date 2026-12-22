import Kernel.Proofs.SysCallAdminXAqLow
import Kernel.Proofs.SysCallAdminXRun
import Kernel.Proofs.SysCallAdminXBell
import Kernel.Proofs.SysCallAdminXPoll
import Kernel.Proofs.SysCallAdminRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.NicAdmin.Submit (Start Tail patch_frame)
open Kernel.Proofs.Direct.NanoTime (mhz)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

section Tick
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {h k : Nat}
  {a c : PlatformState} {o : StepObs}

def PreTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (h : Nat) : Check :=
  fun k a z o => Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf AdminP w e sig k a z o ∨
    AqTick w e sig h k a z o ∨ Kernel.Proofs.Registry.PC.Avoid.OtherStep TailP w e sig k a z o

omit [Kernel.Proofs.NetworkConfig] in
theorem fileAdmin {q : Addr} (hp : Registry.fileBytes q) : Widen AdminP q := by
  have := Registry.file_bounds hp
  exact .inl (.inr ⟨Registry.PC.Journal.kept_input (.inr hp),fun w => by
    unfold Area Window at w; omega⟩)

theorem PreTick.answer (hw : valid w) (s : PreTick w e sig h k a c o) :
    Kernel.Proofs.Direct.SlotModel.NetRow.RxAnswerTick sig k a c o := by
  rcases s with s | s | s
  · have t := s.1.1
    exact ⟨⟨.inl (t.frame.mono fun _ hp => Widen.roles _ hp),s.1.2,t.frame.mono fun _ hp => fileAdmin hp⟩,
      .kernel t.kernel,t.mxcsr,fun _ => .kernel t.kernel⟩
  · exact s.answer hw
  · have t := s.1.1
    exact ⟨⟨.inl (t.frame.mono fun _ hp => ⟨Widen.roles _ hp,fun w => by
        obtain ⟨i,hi⟩ := hp
        have := i.isLt
        unfold Window at w hi; omega⟩),s.1.2,
      t.frame.mono fun _ hp => ⟨fileAdmin hp,fun w => by
        have := Registry.file_bounds hp; unfold Window at w; omega⟩⟩,
      .kernel t.kernel,t.mxcsr,fun _ => .kernel t.kernel⟩

theorem PreTick.rx (s : PreTick w e sig h k a c o) : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  rcases s with s | s | s
  · exact s.2
  · exact s.2
  · exact s.2

def AdminTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (h : Nat) : Check :=
  fun k a z o => PreTick w e sig h k a z o ∨ Kernel.Proofs.Direct.SlotModel.NetRow.AqBellTick w e sig k a z o ∨
    PollTick w e sig k a z o

theorem AdminTick.answer (hw : valid w) (edge : Edge e sig k a c o) (s : AdminTick w e sig h k a c o) :
    Kernel.Proofs.Direct.SlotModel.NetRow.RxAnswerTick sig k a c o := by
  rcases s with s | s | s
  · exact s.answer hw
  · exact s.answer hw
  · exact s.answer hw edge

theorem AdminTick.rx (s : AdminTick w e sig h k a c o) : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  rcases s with s | s | s
  · exact s.rx
  · exact s.source.2
  · rcases s with s | ⟨_,_,rx,_⟩ | ⟨pc,op,s,_,hr,_⟩
    · exact s.2
    · exact rx
    · rw [s.ip]; exact hr

end Tick

section Pre
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k h r : Nat}
  {b0 bb : PlatformState} {live : List RxCompletion} {c : DestroyCommand} {x : View}

theorem preBellRaw (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b0)
    (state : KernelState b0) (call : Destroy.AtAdmin c 0x123fe90 x (view b0))
    (tail0 : memLoad (view b0).ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13)
    (hidx : h = c.index)
    (atAq : ∀ j c1, Span e sig (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf AdminP w e sig) k b0 j c1 →
      c1.cpu.RIP = 0x209db9 →
        RunService.Active e sig bb r live j c1 ∧ c1.nic.dev.ctrl.adminTail = none) :
    ∃ n, Resume.PlanCost e sig (PreTick w e sig h) n k b0 (fun l c3 =>
      ∃ c1 c2 y1 y2 y3, Start 0x123fe48 0x123fe90 h (view b0) y1 ∧ Matches y1 (view c1) ∧
        AqPosted h ((cmdOf c)[2]!.toBitVec) (((cmdOf c)[3]! ||| 1).toBitVec) (view c1) y2 ∧
        HighCert.Matches DmaRun.InputByte y2 (view c2) ∧
        Tail h (view c2) y3 ∧ Matches y3 (view c3) ∧
        HighCert.Ready w e c3 ∧ KernelState c3 ∧ Kept b0 c3 ∧
        Kernel.Proofs.Direct.NetRun.Destroy.Bytes c c3.cpu.external ∧
        RunService.Active e sig bb r live l c3) := by
  have p1 := (openAt (k := k) handler ready state call tail0 hh).history
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable
    (p1.map (Q := PreTick w e sig h) (fun _ _ _ _ _ s => .inl s)) (S := fun l c3 =>
      ∃ c1 c2 y1 y2 y3, Start 0x123fe48 0x123fe90 h (view b0) y1 ∧ Matches y1 (view c1) ∧
        AqPosted h ((cmdOf c)[2]!.toBitVec) (((cmdOf c)[3]! ||| 1).toBitVec) (view c1) y2 ∧
        HighCert.Matches DmaRun.InputByte y2 (view c2) ∧
        Tail h (view c2) y3 ∧ Matches y3 (view c3) ∧
        HighCert.Ready w e c3 ∧ KernelState c3 ∧ Kept b0 c3 ∧
        Kernel.Proofs.Direct.NetRun.Destroy.Bytes c c3.cpu.external ∧
        RunService.Active e sig bb r live l c3) (by
    rintro j c1 ⟨span1,_,rc1,kc1,kp1,_,y1,st,my1⟩
    have pc1 : (view c1).pc = 0x209db9 := my1.pc.trans st.pc
    have b2 : memLoad (view c1).ram (0x123fe90+2) 8 = (cmdOf c)[2]!.toBitVec := by
      rw [cmdOf_get (by decide)]
      exact PrepParams.byte_load ((my1.mem _ (Workspace.input (.inr (.inl
        ⟨by decide,by decide⟩)))).trans (startByte call st 2 (by decide) (by decide) (by decide)))
    have b3 : memLoad (view c1).ram (0x123fe90+3) 8 = ((cmdOf c)[3]! ||| 1).toBitVec := by
      rw [cmdOf_get (by decide),← startOwner call st]
      exact my1.mem.load (inputArea (n := 1) (by decide) (by decide))
    have p2 := aqPlanX (k := j) handler rc1 kc1 (atAq j c1 span1 pc1) pc1 hh
      (by rw [my1.regs]; exact st.offset) (by rw [my1.regs]; exact st.tag)
      (by rw [my1.regs]; exact st.base) (by rw [my1.regs]; exact st.cmd) b2 b3
    refine ⟨_,(p2.map (Q := PreTick w e sig h) (fun _ _ _ _ _ s => .inr (.inl s))).bind
      (m := 5) ?_⟩
    rintro j2 c2 ⟨act2,rc2,kc2,kp2,_,y2,post,my2,_⟩
    have pc2 : (view c2).pc = 0x209dfd := my2.pc.trans post.pc
    have tl2 : memLoad (view c2).ram 0x62a9e0 16 = BitVec.ofNat 16 h := by
      have in2 : Inside Inputs (0x62a9e0 : Addr) 2 :=
        ⟨by decide,by decide,fun p lo hi => Workspace.input (.inl ⟨by simp at lo; omega,
          by simp at hi; omega⟩)⟩
      rw [my2.direct.mem.load in2]
      rw [(post.frame hh).load ⟨by decide,by decide,fun p lo hi aq => by
        have := aqSlot_nat h; unfold AqByte Window at aq; simp at lo hi; omega⟩]
      rw [my1.mem.load in2,st.ram,(patch_frame cmdWs h _).load ⟨by decide,by decide,
        fun p lo hi => ⟨fun w => by
            have lit : (0x123fe90 : Addr).toNat = 0x123fe90 := rfl
            unfold Window at w; rw [lit] at w; simp at lo hi; omega,
          fun eq => by
            have := congrArg BitVec.toNat eq
            rw [show ((0x123fe90 : Addr) + 3).toNat = 0x123fe93 by decide] at this
            simp at lo hi; omega⟩⟩,
        (spillFrame (view b0)).load ⟨by decide,by decide,
        fun p lo hi w => by unfold Window at w; simp at lo hi; omega⟩]
      exact tail0
    have body (j : Nat) (lo : 4 ≤ j) (hi : j < 64) :
        peek (view c1).ram (0x123fe90 + BitVec.ofNat 64 j) = some (cmdOf c)[j]! := by
      rw [cmdOf_get hi]
      have lit : (0x123fe90 : Addr).toNat = 0x123fe90 := rfl
      have at' : ((0x123fe90 : Addr) + BitVec.ofNat 64 j).toNat = 0x123fe90 + j :=
        addr_sum _ j (by omega)
      exact (my1.mem _ (Workspace.input (.inr (.inl ⟨by omega,by omega⟩)))).trans
        (startByte call st j (by omega) (by omega) hi)
    have aq2 := AqPosted.bytes (cmd := cmdOf c) post hh body
    have dmaKeep : Frame DmaRun.InputByte y2.ram c2.cpu.external :=
      fun p hp => my2.mem p (.inl ⟨.inr (.inr (.inl (Send.inputDma hp))),fun _ => hp⟩)
    have data2 : Kernel.Proofs.Direct.NetRun.Destroy.Bytes c c2.cpu.external := by
      refine (Kernel.Proofs.Direct.NetRun.Destroy.Bytes.of_admin (cmd := cmdOf c)
        (fun i hi => cmdOf_get hi) ?_).frame dmaKeep
      rw [← hidx]; exact aq2
    refine ((tailPlan (k := j2) handler rc2 kc2 pc2 hh tl2).history.map (Q := PreTick w e sig h)
      (fun _ _ _ _ _ s => .inr (.inr s))).weaken ?_
    rintro l c3 ⟨tspan,_,rc3,kc3,kp3,_,y3,tl,my3⟩
    have ord := tspan.map fun _ _ _ _ _ s => RunService.OrdinaryCheck.ofKernel s.1.1.kernel
    exact ⟨c1,c2,y1,y2,y3,st,my1,post,my2,tl,my3,rc3,kc3,kp1.trans (kp2.trans kp3),
      data2.frame (act2.slotInputs ord),(act2.ordinary ord).1⟩)
  exact ⟨_,total⟩
end Pre

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
