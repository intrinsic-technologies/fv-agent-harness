import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollError
import Harness.Proofs.ProcessTransportProtectedStack
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s a root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i n : Nat} {vs : List Word}

theorem storeError (h : Point root s cfg z₀ z 0xb0a n vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  have we : DataWritable s Global.net_err 8 := h.access.write (by decide)
  obtain ⟨a,pa,wa⟩ := packetStore (op := opb0a h.pos.wide) h.pos 0xb11 Global.net_err
    (gpr s 0) we (by decide) (pinnedb0a h.pos.wide) ⟨h.pos.ip,we⟩ rfl rfl
  have aa := h.access.keep wa.change
  have ws : DataWritable a Global.state 4 := aa.write (by decide)
  obtain ⟨t,pt,wt⟩ := packetStore (op := opb11 pa.wide) pa 0xb1b Global.state
    (4#32) ws (by decide) (pinnedb11 pa.wide) ⟨pa.ip,ws⟩ rfl rfl
  have ha := h.here.net pa (congrFun wa.regs 4) (fun j _ => congrFun wa.regs j) wa.change
  have ht := ha.net pt (congrFun wt.regs 4) (fun j _ => congrFun wt.regs j) wt.change
  have writes := (h.writes.join (.net wa.change h.high)).join (.net wt.change h.high)
  have route := (h.route.afterError wa.change (by decide)).keep wt.change (by decide)
  have dead : Dead t := readBack wt.toPutBlock (by decide) (by decide)
  have path := (wa.pollBefore (by decide)).join (wt.pollNetwork (by decide) (by decide))
  refine ⟨t,path,ht,writes,h.same,aa.keep wt.change,route,h.reach,
    h.phase,h.online,?_,dead⟩
  intro online
  obtain ⟨p,peer⟩ := h.peer online
  have sock := h.socket.keep h.reach.tracked.valid.1 wa.change (by decide)
  exact ⟨socketState sock h.reach online wt.change (.inr (.inr dead)),p,
    (peer.keep wa.change (by decide)).keep wt.change (by decide)⟩

private theorem errorPath (h : Point root s cfg z₀ z i n vs)
    (path : StablePath 0 s a 0xb0a) (sp : gpr a 4 = gpr s 4) (bp : gpr a 5 = gpr s 5) :
    ∃ t, PollWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  obtain ⟨t,walk,failed⟩ := storeError (h.readOnly path.toProtectedPath.pollPath sp bp)
  exact ⟨t,path.pollNet.join walk,failed⟩

theorem receiveFailure (h : Point root s cfg z₀ z 0xb03 n vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) h.pos).edit (op := opb03 h.pos.wide) 0xb0a 0 _
    (pinnedb03 h.pos.wide) h.pos.ip rfl rfl
  exact errorPath h pa (by rw [ga]; rfl) (by rw [ga]; rfl)

variable [StackModel σ]

private theorem retryPath (h : Point root s cfg z₀ z 0xaf1 n vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) h.pos).edit (op := opaf1 h.pos.wide) 0xaf8 0 _
    (pinnedaf1 h.pos.wide) h.pos.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := opaf8 pa.wide) 0xb0a
    (pinnedaf8 pa.wide) pa.ip rfl rfl
  exact errorPath h pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)

theorem retryFailureStable (h : Point root s cfg z₀ z 0xaf1 n vs) :
    ∃ t, ProtectedWalk s t ∧ StableWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  obtain ⟨t,w,failed⟩ := retryPath h
  exact ⟨t,w.path,w.stable,failed⟩

theorem availableFailure (h : Point root s cfg z₀ z 0xafa n vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) h.pos).edit (op := opafa h.pos.wide) 0xb01 0 _
    (pinnedafa h.pos.wide) h.pos.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := opb01 pa.wide) 0xb0a
    (pinnedb01 pa.wide) pa.ip rfl rfl
  exact errorPath h pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)

theorem resetFailure (h : Point root s cfg z₀ z 0xb8e n vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) h.pos).edit (op := opb8e h.pos.wide) 0xb95 0 _
    (pinnedb8e h.pos.wide) h.pos.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := opb95 pa.wide) 0xb0a
    (pinnedb95 pa.wide) pa.ip rfl rfl
  exact errorPath h pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)

theorem mssFailure (h : Point root s cfg z₀ z 0xb9a n vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ Failed root t cfg z₀ z n vs := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) h.pos).edit (op := opb9a h.pos.wide) 0xba1 0 _
    (pinnedb9a h.pos.wide) h.pos.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := opba1 pa.wide) 0xb0a
    (pinnedba1 pa.wide) pa.ip rfl rfl
  exact errorPath h pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
