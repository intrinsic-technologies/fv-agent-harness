import Kernel.Proofs.NicExecDispatch
import Kernel.Proofs.NicExecStop
import Kernel.Proofs.NicExecPreserve
import Kernel.Proofs.ConsoleRunController
import Kernel.Proofs.BusMemoryWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i j : Nat} {x y : View} {r : Regs} {on : Bool}
  {m n : Ram} {v : BitVec 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem flagLoad (m : Ram) :
    memLoad m 0x62a9d8 32 = (ramReadU32 m KernelLinkMap.pinned.nicOnlineFlag).toBitVec :=
  let u : Uart.Bus := ⟨m,0,[],[]⟩
  (BusMemory.load_ram u 0x62a9d8 32 (by decide)).symm.trans
    (BusMemory.load_dword u 0x62a9d8 (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem countLoad (m : Ram) :
    memLoad m 0x62a9e0 16 = (ramReadU16 m KernelLinkMap.pinned.adminCountAddr).toBitVec :=
  let u : Uart.Bus := ⟨m,0,[],[]⟩
  (BusMemory.load_ram u 0x62a9e0 16 (by decide)).symm.trans
    (BusMemory.load_u16 u 0x62a9e0 (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem statusOff (atI : traceWith e sig b₀ i = b) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i false := by
  refine Console.from_controller ?_ (fun no => by contradiction)
  rw [atI]
  exact UInt32.toBitVec_inj.mp ((flagLoad _).symm.trans down)

def ReportOutside (p : Addr) := ¬ Window 0x123fe88 8 p ∧ ¬ Window 0x62a9dc 4 p

structure Reporting (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = 0x20a130
  sp : y.regs[4] = 0x123fe88
  read : memLoad y.ram 0x123fe88 64 = 0x208f12
  code : memLoad y.ram 0x62a9dc 32 = v
  frame : Frame ReportOutside x.ram y.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem reportUp (pc : x.pc = 0x208ed0) (sp : x.regs[4] = 0x123fe90)
    (up : memLoad x.ram 0x62a9d8 32 ≠ 0) : GuardCert 5 x (Reporting x 5) := by
  apply (onlineReport pc sp up).weaken
  intro y h
  refine ⟨h.pc,h.sp,h.read,?_,?_⟩
  · rw [h.ram,read_past _ _ _ _ _ (by decide)]
    exact read_back x.ram 0x62a9dc 5#32 (by decide) (by decide)
  · rw [h.ram]
    refine Frame.afterWrite _ _ _ ?_ (by decide) (fun _ hp lo hi => hp.1 ⟨lo,hi⟩)
    exact Frame.afterWrite x.ram 0x62a9dc 5#32 (.refl _) (by decide) (fun _ hp lo hi => hp.2 ⟨lo,hi⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem reportDown (pc : x.pc = 0x20947b) (sp : x.regs[4] = 0x123fe70)
    (saved : StopSaved r x.ram) :
    GuardCert 5 x (Reporting x (memLoad x.ram 0x62a9dc 32)) := by
  apply (stopExit pc sp saved).bind (m := 1)
  intro u out
  apply (guardReport out.pc out.sp).weaken
  intro y h
  refine ⟨h.pc,h.sp,h.read,?_,?_⟩
  · rw [h.ram,out.ram]
    exact read_past _ _ _ _ _ (by decide)
  · rw [h.ram,out.ram]
    exact Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp.1 ⟨lo,hi⟩)

structure ReportEntry (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (v : BitVec 32) (c : PlatformState) : Prop where
  live : Live.Ready w e c
  pc : c.cpu.RIP = 0x20a130
  sp : c.cpu.GPR[4] = 0x123fe88
  ret : memLoad c.cpu.external 0x123fe88 64 = 0x208f12
  code : memLoad c.cpu.external 0x62a9dc 32 = v
  count : memLoad c.cpu.external 0x62a9e0 16 = memLoad b.cpu.external 0x62a9e0 16
  flag : ramReadU32 c.cpu.external KernelLinkMap.pinned.nicOnlineFlag =
    ramReadU32 b.cpu.external KernelLinkMap.pinned.nicOnlineFlag
  frame : Frame (fun p => Resume.StableByte w p ∧ ReportOutside p) b.cpu.external c.cpu.external

theorem reportPlan (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : GuardCert 5 (view b) (Reporting (view b) v)) :
    Resume.PlanCost e sig (Guarded w e sig) 5 i b (fun _ c => ReportEntry w e b v c) := by
  apply (followGuard (sig := sig) (i := i) he h cert).weaken
  rintro j c ⟨live,y,out,mt,stable⟩
  have regs : c.cpu.GPR = y.regs := mt.regs
  have frame : Frame (fun p => Resume.StableByte w p ∧ ReportOutside p)
      b.cpu.external c.cpu.external :=
    (out.frame.mono fun _ hp => hp.2).trans (stable.mono fun _ hp => hp.1)
  refine ⟨live,mt.pc.trans out.pc,by rw [regs]; exact out.sp,
    (mt.mem.load (a := 0x123fe88) (n := 64) (by direct_guard [])).trans out.read,
    (mt.mem.load (a := 0x62a9dc) (n := 32) (by direct_guard [])).trans out.code,?_,?_,frame⟩
  · apply frame.load
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨Inputs.stable h.cpu.world (.inl (.inl (by omega))),?_⟩
    unfold ReportOutside Window
    omega
  · apply MacLog.flag_frame
    intro k
    apply frame
    refine ⟨Inputs.stable h.cpu.world (.inl (.inl (MacLog.flag_bss k))),?_⟩
    change ReportOutside (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 k.val)
    unfold ReportOutside Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega

theorem ReportEntry.countBound (h : ReportEntry w e b v c)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    (ramReadU16 c.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat ≤ 11 := by
  change (ramReadU16 c.cpu.external KernelLinkMap.pinned.adminCountAddr).toBitVec.toNat ≤ 11
  rw [← countLoad, h.count]
  exact bound

theorem ReportEntry.saved (h : ReportEntry w e b v c) (before : Saved r b.cpu.external) :
    Saved r c.cpu.external := by
  apply before.frame
  apply h.frame.mono
  intro p hp
  unfold Window at hp
  refine ⟨Inputs.stable h.live.cpu.world (.inl (.inr (.inl (by omega)))),?_⟩
  unfold ReportOutside Window
  omega

theorem reportStatus (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : GuardCert 5 (view b) (Reporting (view b) v))
    (status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i on)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) :
    Resume.PlanCost e sig (Guarded w e sig) 5 i b (fun j c =>
      ReportEntry w e b v c ∧ Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j on) := by
  apply (reportPlan (sig := sig) (i := i) he h cert).history.weaken
  rintro j c ⟨path,_,entry⟩
  exact ⟨entry,status.through atI cov h.dma path
    (fun _ _ _ _ _ q => Console.quiet_bar q.1) entry.flag⟩

theorem onlinePlan (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i true)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) :
    Resume.PlanCost e sig (Guarded w e sig) 5 i b (fun j c =>
      ReportEntry w e b 5 c ∧ Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j true) := by
  have raised := status.published.1
  rw [atI] at raised
  have up : memLoad b.cpu.external 0x62a9d8 32 ≠ 0 := by
    rw [flagLoad,raised]
    decide
  exact reportStatus he h (reportUp (x := view b) pc sp up) status atI cov

end Kernel.Proofs.Direct.NicExec
