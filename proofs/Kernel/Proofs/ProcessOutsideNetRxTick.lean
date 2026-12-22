import Kernel.Proofs.ProcessOutsideCost
import Kernel.Proofs.HighCopyIngressNetRxWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Net
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Checked.Ena Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open SlotModel (KernelHandler KernelState)
open SlotModel.NetRow
open SlotModel.NetRun.Rx (FilterStart index)
open SlotModel.StackOnly.HighCert (RxStart RxPost RxUnchanged)
open Direct.IngressFilter (Installed callCost ScheduledExit)
open Direct.RunIngress.RxCopy (RxLive)
open Direct.RunService (Reading Active Resident Counters Payload Held Ends)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

omit [Kernel.Proofs.NetworkConfig] in
theorem inputFrame {m n : Ram} (fr : Frame Direct.Inputs m n) : Frame FsRun.Metadata m n :=
  fr.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records (.inl hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem nicFree (hw : valid w) {p : Addr} (hp : FsRun.Metadata p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  intro nic
  unfold NicMemory at nic
  rw [nic_addr hw] at nic
  change DeviceSafe p at nic
  unfold DeviceSafe at nic
  unfold FsRun.Metadata Window at hp
  omega

theorem payloadFrame {b a c : PlatformState} {j h k : Nat} {pkt : RxCompletion}
    {live : List RxCompletion} {va cap : Addr} {m : Ram} {o : StepObs}
    (hit : RxPayloadTick w e sig b j h pkt live va cap m k a c o) :
    Frame FsRun.Metadata a.cpu.external c.cpu.external := by
  have step := hit.toRxCopyTick.visit.1
  obtain ⟨hw,dma,bar⟩ := step.trace.config
  intro p hp
  have bound := FsRun.TableBytes.records (show FsRun.TableBytes p from .inl hp)
  unfold FsRun.Records at bound
  apply step.trace.trace.replays.unchangedRead step.trace.trace.edge dma bar
  · exact nicFree hw hp
  · apply MacLog.select.empty.mpr
    intro v stored
    have wr := step.trace.journal stored (by unfold SlotModel.StackOnly.Workspace; omega)
      (by rw [InterruptFrame.inside]; omega)
    obtain ⟨_,_,access,_⟩ := wr
    have := UserState.slot_high (userByteAddress_in_slot access)
    omega

section
variable {x : PlatformState} {i : Nat}

theorem pollTick {h : Nat} (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e x) (state : KernelState x) (ip : x.cpu.RIP = 0x20970f)
    (reg : (view x).regs[1] = index h) :
    Cost e sig (RxLoadTick w e sig b) 1 i x (RxPolled w e sig h i x) :=
  (rxPollTyped b handler ready state ip reg).map fun _ _ _ _ _ s =>
    ⟨s,inputFrame (s.inputs ready.world)⟩
end

section
variable {boot x : PlatformState} {i h : Nat} {live : List RxCompletion} {c : RxCompletion}

theorem fields (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = 0x209744) (ptr : (view x).regs[13] = 0x1605000)
    (idx : (view x).regs[1] = index h) :
    Cost e sig (RxLoadTick w e sig boot) 3 i x
      (RxFetched w e sig boot h c live x 0x209756
        (Vector.set (Vector.set (Vector.set (view x).regs 14 (bump c.id)) 3 (bump c.len))
          1 (bump c.metadata.offset.toNat))) :=
  (rxFields handler ready state inv ip ptr idx).map fun _ _ _ _ _ s =>
    ⟨s,inputFrame (s.inputs ready.world)⟩

theorem readEnds (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = 0x209789) (ptr : (view x).regs[13] = 0x1605000)
    (idx : (view x).regs[0] = index h) :
    Cost e sig (RxLoadTick w e sig boot) 1 i x (fun j y =>
      ∃ v : Addr, ((~~~(v.setWidth 32)) &&& 0x0c000000 = 0 ↔ Ends c) ∧
        RxFetched w e sig boot h c live x 0x20978e (Vector.set (view x).regs 0 v) j y) :=
  (rxReadEnds handler ready state inv ip ptr idx).map fun _ _ _ _ _ s =>
    ⟨s,inputFrame (s.inputs ready.world)⟩
end

section
variable {b a : PlatformState} {i h : Nat} {u v : View}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

theorem filterPlan (handler : KernelHandler w e sig)
    (start : FilterStart pkt u v) (mt : Matches v (view a))
    (ready : SlotModel.HighCert.Ready w e a) (state : KernelState a)
    (config : Installed a.cpu.external (effectiveCfg pin w.deviceMac))
    (inv : Reading e sig b h pkt live i a)
    (pay : Payload a.cpu.external pkt.id pkt.metadata.offset.toNat f) (size : f.size = pkt.len) :
    Cost e sig (RxFilterTick w e sig b i a h pkt live f) (callCost f.size) i a
      (fun j c => Reading e sig b h pkt live j c ∧ Frame (Held pkt) a.cpu.external c.cpu.external ∧
        ScheduledExit (effectiveCfg pin w.deviceMac) f w e a c) :=
  (rxFilterPlan handler start mt ready state config inv pay size).map fun _ _ _ _ _ s =>
    ⟨s,inputFrame (s.stable.mono fun _ hp => Inputs.stable ready.world hp)⟩
end

section
variable {b a : PlatformState} {pkt : RxCompletion} {live : List RxCompletion} {h i : Nat}

theorem descriptor (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (state : KernelState a)
    (active : Reading e sig b h pkt live i a)
    (ip : a.cpu.RIP = 0x209834) (ptr : (view a).regs[13] = 0x1605000)
    (idx : (view a).regs[2] = index (h+32)) (reg : (view a).regs[14] = bump pkt.id)
    (pool : (view a).regs[1].setWidth 32 = BitVec.ofNat 32 (0x1610000 + pkt.id * 2048))
    (tail : NicBar.Rx.tail a.cpu.external (h+32)) :
    Cost e sig (RxSqTick w e sig) 9 i a (RxSubmitted w e sig b h pkt live a) :=
  (rxDescriptorPlan handler ready state active ip ptr idx reg pool tail).map
    fun _ _ _ _ _ s => ⟨s,inputFrame s.frame⟩
end

section
variable {b a c : PlatformState} {i h : Nat} {pkt : RxCompletion} {live : List RxCompletion}

theorem doorbell (handler : KernelHandler w e sig)
    (cut : RxBellCut w e sig b h pkt live a i c)
    (maps : NicBar.Tables c.cpu.external c.cpu.CR3) (mem : NicBar.Backed c.cpu.external) :
    Cost e sig (RxBellTick w e sig b h pkt live) 1 i c (fun j d =>
      NicBar.KernelResult w e sig 0x20988f Reg.rxSqDb 1 i c j d ∧
      Active e sig b (h+1) live j d ∧ Counters d.cpu.external (h+1) ∧
      Resident e sig b (h+1) j d) :=
  (rxDoorbellPlan handler cut maps mem).map fun _ _ _ _ _ s =>
    ⟨s,inputFrame (s.frame cut.ready.world)⟩
end

section
variable {b a : PlatformState} {j h k : Nat} {va cap : Addr}
  {pkt : RxCompletion} {live : List RxCompletion}

theorem payload (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e a)
    (state : KernelState a) (active : Reading e sig b h pkt live k a)
    (start : RxStart pkt va cap (view a)) (layout : Direct.UserMap.LayoutWords a.cpu.external)
    (tree : UserState.Tree a.cpu.external 0) (back : UserRun.SlotBacked a.cpu.external 0)
    (bytes : RxLive (RunIngress.accept w) e sig b pkt cap k)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35)
    (dest : va = regRdi (traceWith e sig b j).cpu)
    (size : cap = regRsi (traceWith e sig b j).cpu) :
    ∃ n, Cost e sig (RxPayloadTick w e sig b j h pkt live va cap a.cpu.external)
      (9+(n+4)) k a (fun l d =>
        (RxPost w e sig b h pkt live k a va cap l d ∧
          Frame RxUnchanged a.cpu.external d.cpu.external) ∧
        traceWith e sig b l = d ∧ CoveredPrefix e sig b l ∧
        Reading e sig b h pkt live l d ∧ RxLive (RunIngress.accept w) e sig b pkt cap l ∧
        Transport.request FsRun.lm pin (traceWith e sig b) j l 35) := by
  obtain ⟨n,plan⟩ := rxPayloadFramePlan handler ready state active start layout tree back
    bytes req dest size
  exact ⟨n,plan.map fun _ _ _ _ _ s => ⟨s,payloadFrame s⟩⟩
end

end Kernel.Proofs.Direct.ProcessOutside.Net
