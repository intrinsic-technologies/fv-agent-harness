import Harness.Proofs.ProcessTransportPollProtectedClean
import Harness.Proofs.ProcessTransportPollTailInterface
import Harness.Proofs.HighMainCertStablePath
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops Global
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {n : Nat} {vs : List Word}

theorem Point.traceFlight (h : Point root s cfg z₀ z 0xab9 n vs) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr root).toNat s t ∧
      (Point root t cfg z₀ z 0xb7b n vs ∨
      Point root t cfg z₀ z 0xacb n vs ∧ z.phase = .online) := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := (stackPtr root).toNat) h.pos).edit (op := opab9 h.pos.wide) 0xabf 0
    ((memLoad s.external snd_una 32).setWidth 64) (pinnedab9 h.pos.wide)
    ⟨h.pos.ip,h.access.read (x := snd_una) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := opabf pa.wide) 0xac5 (pinnedabf pa.wide)
    ⟨pa.ip,(h.access.same pa.mem).read (x := snd_nxt) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := opac5 pb.wide) 0xb7b 0xacb 4
    (pinnedac5 pb.wide) pb.ip rfl rfl
  have flag : CoreTransfer.status b = cmpSpec (dword a 0) (memLoad a.external snd_nxt 32) :=
    sameFlags eb.flags
  have ax : dword a 0 = memLoad s.external snd_una 32 := by
    rw [dword,ga]
    change ((memLoad s.external snd_una 32).setWidth 64).setWidth 32 = _
    simp
  rw [CoreTransfer.cond,condHolds_4,flag,cmpSpec_ZF,ax,pa.mem] at pt
  have q := h.readOnly pt.toProtectedPath.pollPath (by change gpr t 4 = _; rw [gt,gb,ga]; rfl)
    (by rw [gt,gb,ga]; rfl)
  refine ⟨t,pt.safe,pt.stable,?_⟩
  split at q
  · exact .inl q
  · rename_i ne
    refine .inr ⟨q,?_⟩
    rcases h.phase with syn | live
    · have initial := h.socket.syn (.inr syn)
      exact False.elim (ne (beq_iff_eq.mpr (initial.una.trans initial.nxt.symm)))
    · exact live

theorem Point.traceDeadline (h : Point root s cfg z₀ z 0xad0 n vs) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr root).toNat s t ∧
      (Point root t cfg z₀ z 0xb7b n vs ∨
      Point root t cfg z₀ z 0xadd n vs) := by
  obtain ⟨a,pa,ga,_⟩ := (StablePath.start (top := (stackPtr root).toNat) h.pos).plain (op := opad0 h.pos.wide)
    0xad7 (pinnedad0 h.pos.wide) ⟨h.pos.ip,h.access.read (x := rto_deadline) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opad7 pa.wide) 0xb7b 0xadd 2
    (pinnedad7 pa.wide) pa.ip rfl rfl
  have q := h.readOnly pt.toProtectedPath.pollPath (congrFun (gt.trans ga) 4) (congrFun (gt.trans ga) 5)
  refine ⟨t,pt.safe,pt.stable,?_⟩
  split at q
  · exact .inl q
  · exact .inr q

variable [Separate σ]

theorem Point.traceRetries (h : Point root s cfg z₀ z 0xadd n vs) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr root).toNat s t ∧
      (Point root t cfg z₀ z 0xaf1 n vs ∨
      Point root t cfg z₀ z 0xb36 n vs) := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := (stackPtr root).toNat) h.pos).edit (op := opadd h.pos.wide)
    0xae3 0 _ (pinnedadd h.pos.wide) ⟨h.pos.ip,h.access.read (x := retries) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opae3 pa.wide) 0xae6 1 _
    (pinnedae3 pa.wide) pa.ip rfl rfl
  have qb := h.readOnly pb.toProtectedPath.pollPath (by change gpr b 4 = _; rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have room : DataWritable b retries 4 := qb.access.write (by decide)
  obtain ⟨c,pc,wc⟩ := packetStore (op := opae6 pb.wide) pb.toAt 0xaec retries
    (dword b 1) room (by decide) (pinnedae6 pb.wide) ⟨pb.ip,room⟩ rfl rfl
  have qc := qb.net pc (congrFun wc.regs 4) (fun j _ => congrFun wc.regs j) wc.change
  obtain ⟨d,pd,gd,_⟩ := (StablePath.start (top := (stackPtr root).toNat) pc).plain (op := opaec pc.wide) 0xaef
    (pinnedaec pc.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.branch (op := opaef pd.wide) 0xb2f 0xaf1 12
    (pinnedaef pd.wide) pd.ip rfl rfl
  have qe := qc.readOnly pe.toProtectedPath.pollPath (congrFun (ge.trans gd) 4) (congrFun (ge.trans gd) 5)
  have path := pb.safe.join ((wc.network (by decide) (by decide)).join pe.safe)
  have stable := pb.stable.join ((StableWalk.change wc.next wc.change
    (Nat.le_trans (by decide) h.high)).join pe.stable)
  split at qe
  · have slot : DataWritable e 0x10002f2f0 8 := qe.access.write (by decide)
    obtain ⟨t,pt,wt⟩ := packetStore (op := opb2f qe.pos.wide) qe.pos 0xb36 0x10002f2f0
      (memLoad e.external 0x10002f2f0 64 + 1) slot (by decide) (pinnedb2f qe.pos.wide)
      ⟨qe.pos.ip,slot,qe.access.rmw (x := 0x10002f2f0) (by decide)⟩ rfl rfl
    exact ⟨t,path.join (wt.network (by decide) (by decide)),
      stable.join (.change wt.next wt.change (Nat.le_trans (by decide) h.high)),.inr (qe.net pt (congrFun wt.regs 4)
      (fun j _ => congrFun wt.regs j) wt.change)⟩
  · exact ⟨e,path,stable,.inl qe⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
