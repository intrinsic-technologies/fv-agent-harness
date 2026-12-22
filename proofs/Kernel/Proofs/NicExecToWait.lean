import Kernel.Proofs.NicExecToReset
import Kernel.Proofs.NanoTimeFrequency
import Kernel.Proofs.NicExecCounters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i j k : Nat} {m n : Ram} {x y : View}
  {p : Addr} {o : StepObs} {r : Regs}

omit [Kernel.Proofs.NetworkConfig] in
theorem stopFrequency (hw : valid w) (fr : Frame (StopOutside w) m n) :
    NanoTime.mhz n = NanoTime.mhz m := by
  apply NanoTime.freq_frame
  apply fr.mono
  intro p hp
  refine ⟨⟨Inputs.stable hw (.inr (.inr (.inl hp))),?_⟩,?_,?_⟩
  · unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe
    unfold inData at hp
    omega
  all_goals unfold inData at hp; unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem noTxOfSilent (s : NicAdmin.Silent i a b o) : EgressRun.QuietTx i a b o := by
  apply List.filter_eq_nil_iff.mpr
  intro ev mem yes
  exact (s.bar ev mem).1 (beq_iff_eq.mp yes)

def WaitOutside (w : InitialWorld) (p : Addr) :=
  NicAdmin.Protected w p ∧ ¬ Window 0x123fe68 8 p

omit [Kernel.Proofs.NetworkConfig] in
theorem WaitOutside.narrow (hp : StopOutside w p) : WaitOutside w p := by
  refine ⟨hp.1,?_⟩
  have away := hp.2.1
  unfold Window at *
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem WaitCall.frame (h : WaitCall x y) :
    Frame (fun p => ¬ Window 0x123fe68 8 p) x.ram y.ram := by
  rw [h.ram]
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp ⟨lo,hi⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem StopSaved.waitFrame (h : StopSaved r m) (hw : valid w) (fr : Frame (WaitOutside w) m n) :
    StopSaved r n := by
  apply h.frame
  apply fr.mono
  intro p hp
  refine ⟨protectedOfWorkspace hw ?_,?_⟩
  · unfold Workspace
    unfold Window at hp
    omega
  · unfold Window at *
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem waitWords (hw : valid w) (fr : Frame (WaitOutside w) m n) :
    Frame (Window 0x62a9d8 8) m n := by
  apply fr.mono
  intro p hp
  refine ⟨protectedOfWorkspace hw ?_,?_⟩
  · unfold Workspace
    unfold Window at hp
    omega
  · unfold Window at *
    omega

def StopStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t x y obs => ClearStep w e sig t x y obs ∨ NicBar.Checked w e sig t x y obs

structure AtWait (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209c30
  sp : c.cpu.GPR[4] = 0x123fe68
  ret : memLoad c.cpu.external 0x123fe68 64 = 0x209471
  di : c.cpu.GPR[7] = 8
  si : c.cpu.GPR[6] = 8
  base : c.cpu.GPR[3] = 0xa8000054
  reset : c.nic.dev = NicAdmin.ResetPhase.resetting.device
  response : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  saved : ∃ r, StopSaved r c.cpu.external
  off : memLoad c.cpu.external 0x62a9d8 32 = 0
  code : memLoad c.cpu.external 0x62a9dc 32 = failureCode (view b)
  frame : Frame (StopOutside w) b.cpu.external c.cpu.external

theorem AtWait.frequency (h : AtWait w e b c) (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    NanoTime.mhz c.cpu.external ≠ 0 := by
  rw [stopFrequency h.ready.cpu.world h.frame]
  exact nz

theorem AtReset.wait (h : AtReset w e b a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (StopStep w e sig) 6 i a
      (fun j c => AtWait w e b c ∧ Span e sig EgressRun.QuietTx i a j c) := by
  have bar := stopProgram (i := i) (sig := sig) he h.ready h.idle h.pc h.base
  refine (bar.map (Q := StopStep w e sig) fun _ _ _ _ _ u => .inr u).bind (m := 3) ?_
  rintro k d ⟨ready,ip,regs,reset,addr,mem,l,t,cmd,config⟩
  have stack : d.cpu.GPR[4] = 0x123fe70 := by rw [regs,h.sp]
  have call := (followGuard (i := k) (sig := sig) he ready.toReady
    (stopWait (x := view d) ip stack)).history
  refine (call.map (Q := StopStep w e sig) fun _ _ _ _ _ u => .inl (.guard u)).weaken ?_
  rintro j c ⟨path,_,live,x,atCall,mt,stable⟩
  have quiet : Span e sig (Quiet w e sig) k d j c := path.map fun _ _ _ _ _ q => q.1
  obtain ⟨dev,cfg,ptr,silent⟩ := NicAdmin.ResetPhase.quiet_span (r := .resetting)
    reset ready.dma quiet
  have post : Frame (WaitOutside w) d.cpu.external c.cpu.external :=
    (atCall.frame.mono fun _ hp => hp.2).trans (stable.mono fun _ hp => hp.1.1)
  have kept : Frame (WaitOutside w) a.cpu.external c.cpu.external :=
    (mem.mono fun _ hp => hp.1).trans post
  have hw := live.cpu.world
  have final := readyAfter ready quiet live (stopTables hw (post.mono fun _ hp => WaitOutside.narrow hp))
  have gprs : c.cpu.GPR = x.regs := mt.regs
  have bx : x.regs[3] = d.cpu.GPR[3] := atCall.bx
  have words := waitWords hw kept
  have area : Inside (Window 0x62a9d8 8) 0x62a9d8 8 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  obtain ⟨r,saved⟩ := h.saved
  refine ⟨⟨final,mt.pc.trans atCall.pc,by rw [gprs]; exact atCall.sp,?_,
    by rw [gprs]; exact atCall.di,by rw [gprs]; exact atCall.si,
    by rw [gprs,bx,regs,h.base],dev,?_,⟨r,saved.waitFrame hw kept⟩,
    (words.load (a := 0x62a9d8) (n := 32) (area.sub 0 4 (by decide))).trans h.off,
    (words.load (a := 0x62a9dc) (n := 32) (area.sub 4 4 (by decide))).trans h.code,
    h.frame.trans (kept.mono fun _ hp => WaitOutside.narrow hp)⟩,?_⟩
  · exact (mt.mem.load (a := 0x123fe68) (n := 64) (by direct_guard [])).trans atCall.read
  · rw [cfg,NicAdmin.response_ptr_frame _ (ptr.mono fun _ hp => .inr hp)]
    exact addr
  · exact (cmd.noTx.trans (config.silent.map fun _ _ _ _ _ s => noTxOfSilent s)).trans
      (silent.map fun _ _ _ _ _ s => noTxOfSilent s)

theorem toWait (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Resume.PlanCost e sig (StopStep w e sig) (failureCount (view b) + 14) i b
      (fun j c => AtWait w e b c ∧ Span e sig EgressRun.QuietTx i b j c) := by
  have pre := (toReset (i := i) (sig := sig) he h idle pc sp down).history
  refine (pre.map (Q := StopStep w e sig) fun _ _ _ _ _ u => .inl u).bind (m := 6) ?_
  rintro k a ⟨path,_,atReset⟩
  refine (atReset.wait (i := k) (sig := sig) he).weaken ?_
  rintro j c ⟨post,noTx⟩
  exact ⟨post,(path.map fun _ _ _ _ _ q => q.1.noTx).trans noTx⟩

end Kernel.Proofs.Direct.NicExec
