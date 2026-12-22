import Kernel.Proofs.VisitTxSendPool
import Kernel.Proofs.HighCopyIngressNetRxTxVisit
import Kernel.Proofs.VisitTxSendAddress
import Kernel.Proofs.VisitTxFilterRead
import Kernel.Proofs.RunGuardCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Direct.SlotModel.StackOnly.HighCert (NoRxBooked skipBooked)
open Direct.SlotModel.EgressRun (Payload Holds)
open Direct.SlotModel.EgressRun.Filter (Arguments Settings addresses)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k n p h : Nat} {f : ByteArray}
  {x y : View} {cfg : FilterConfig} {Q : View → Prop}

def FilterTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  NoRxBooked Payload (fun _ _ => False) w e sig

theorem filterHoldsFrom (start : RunService.Active e sig b h [] i a)
    (span : Span e sig (FilterTick w e sig) i a k c) (bound : f.size ≤ 1514) :
    Span e sig (Holds f) i a k c := by
  refine (span.fold (fun l z => RunService.Active e sig b h [] l z ∧
    Span e sig (Holds f) i a l z) ⟨start,.zero _ _⟩ ?_).2
  rintro l u v obs ⟨active,path⟩ edge step
  have safe := Pool.filter.preserves step.1
  exact ⟨(active.edge edge safe).1,path.snoc edge
    (EgressRun.holds_step step.1.1.trace.trace (fun _ _ bad => bad.elim) bound
      (active.stepTargets edge safe))⟩

def FilterBody (w : InitialWorld) (cfg : FilterConfig) (f : ByteArray) : Prop :=
  ∀ {x : View}, x.pc = 0x2065b7 → Arguments f x → x.regs[2].toNat = f.size →
    x.regs[3].toNat = f.size → Settings x.ram cfg → addresses cfg f = true →
    x.regs[4] = 0x123fef8 → memLoad x.ram 0x123fef8 64 = 0x209523 →
    ∃ n, Mac.PacketRun w n x (fun z => EgressRun.Filtered cfg f z ∧
      z.regs[4] = 0x123ff00 ∧ z.regs[3] = x.regs[3] ∧ z.regs[15] = x.regs[15] ∧
      Frame (fun q => ¬ Window 0x123fee8 16 q) x.ram z.ram)

omit [Kernel.Proofs.NetworkConfig] in
theorem filterBranch (body : FilterBody w cfg f) (pre : Mac.Header cfg f x y)
    (ip : y.pc = if addresses cfg f then 0x2065b7 else 0x2066e8) :
    ∃ n, Mac.PacketRun w n y (Mac.Returned cfg f x) := by
  by_cases ok : addresses cfg f = true
  · obtain ⟨n,path⟩ := body (ip.trans (ite_eq_left ok))
      pre.arg pre.len pre.bx pre.settings ok pre.sp pre.ret
    refine ⟨n,path.weaken ?_⟩
    rintro z ⟨filtered,sp,bx,idx,fr⟩
    exact pre.finish filtered sp bx idx fr
  · exact ⟨2,.ofDirect (pre.reject (ip.trans (ite_eq_right ok)))⟩

theorem filterPart (handler : KernelHandler w e sig) (path : Mac.PacketRun w n x Q)
    (ready : HighCert.Ready w e c) (kernel : KernelState c) (keep : Kept a c)
    (data : DataKept a c) (mt : Direct.HighCert.Matches Payload x (view c))
    (fr : Frame (Resume.StableByte w) x.ram c.cpu.external)
    (active : RunService.Active e sig b h [] i c) :
    Resume.PlanCost e sig (FilterTick w e sig) n i c (fun l d =>
      RunService.Active e sig b h [] l d ∧ HighCert.KernelResult Payload w e a Q d) := by
  have policy : Direct.HighCert.Policy e sig (HighCert.Trace Payload (fun _ _ => False) w e sig)
      Payload (RunService.Active e sig b h []) :=
    RunService.Active.slot_policy (fun _ _ bad => bad.elim) (fun _ _ bad => bad.elim)
      (fun _ hit => .inl hit.2.input)
  apply (skipBooked (k := i) path handler ready kernel mt fr
    (fun _ _ bad => bad.elim) policy active).weaken
  rintro _ d ⟨post,_,rdy,state,kept,dat,out⟩
  exact ⟨post,rdy,state,keep.trans kept,data.trans dat,out⟩

def FilterReturn (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (cfg : FilterConfig) (f : ByteArray) : Resume.Post := fun _ d =>
  HighCert.KernelResult Payload w e a (Mac.Returned cfg f (view a)) d

theorem filterAddresses (handler : KernelHandler w e sig)
    (read8 : Mac.ByteReads w) (body : FilterBody w cfg f)
    (pre : RunService.Active e sig b h [] i c ∧ HighCert.KernelResult Payload w e a
      (fun y => y.pc = 0x206533 ∧ Mac.Header cfg f (view a) y) c) :
    ∃ n, Resume.PlanCost e sig (FilterTick w e sig) n i c (FilterReturn w e a cfg f) := by
  obtain ⟨active,ready,kernel,kept,data,x,⟨ip,hdr⟩,mt,fr⟩ := pre
  have mac := Mac.runAddresses (cfg := cfg) read8 hdr.arg ip hdr.settings.peer hdr.settings.self
  have run := filterPart (i := i) handler mac ready kernel kept data mt fr active
  refine Exists.elim (RunGuardCold.Cost.bindVariable (S := FilterReturn w e a cfg f) run ?_)
    (fun _ plan => ⟨_,plan⟩)
  rintro l d ⟨post,now,state,keep,dat,y,move,same,stable⟩
  obtain ⟨n,path⟩ := filterBranch body (hdr.after move) move.atPc
  exact ⟨n,(filterPart handler path now state keep dat same stable post).weaken fun out => out.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem packetReads : Mac.ByteReads w := by
  intro _ _ _ _ _ _ _ _ _ packet load skip ip index hi ea cont
  exact EgressRun.Filter.VisitTx.step8 packet load skip ip index hi ea cont

theorem filterStart (handler : KernelHandler w e sig) (read8 : Mac.ByteReads w)
    (body : FilterBody w cfg f) (ready : HighCert.Ready w e c) (kernel : KernelState c)
    (active : RunService.Active e sig b h [] i c) (call : EgressRun.Call c f)
    (size : 54 ≤ f.size ∧ f.size ≤ 1514) (settings : Settings c.cpu.external cfg)
    (sp : (view c).regs[4] = 0x123ff00) :
    ∃ n, Resume.PlanCost e sig (FilterTick w e sig) (4 + n) i c (FilterReturn w e c cfg f) := by
  have beginCall := Mac.header call size settings sp
  have first := filterPart (i := i) handler (.ofDirect beginCall) ready kernel
    (.refl c) (.refl c) (.refl _) (.refl _) active
  exact RunGuardCold.Cost.bindVariable first fun pre => filterAddresses handler read8 body pre

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
