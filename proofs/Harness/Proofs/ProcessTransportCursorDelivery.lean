import Harness.Proofs.ProcessTransportCursorCut
import Harness.Proofs.ProcessTransportCursorPosted
import Harness.Proofs.ProcessTransportCursorSegment

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessWire (Bell NoBell submissionGap)
open _root_.Harness.Proofs.ProcessSlotTransport (Agree WindowMapped)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open JobChannel.CoreTransfer JobChannel.Gate
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
  {a : _root_.Harness.Proofs.Headline.Transport.Action} {f : ByteArray} {s : Slot.CPU}

structure Sending (r : KernelRun) (j : Nat) (s : Slot.CPU) (f : ByteArray) : Prop where
  call : Call _root_.Harness.Spec.Runtime.large r.state 0 j
  mapped : WindowMapped Slot.pages 0 (r.state j).cpu.external
  sim : ∃ known, Agree 0 known s (r.state j)
  number : gpr s 0 = 34
  ptr : gpr s 7 = Global.txf
  len : (gpr s 6).toNat = f.size
  bytes : Resident s.external Global.txf f.data.toList

theorem Sending.args {j : Nat} (issue : Sending r j s f) :
    nr r.state j = 34 ∧ (regRsi (r.state j).cpu).toNat = f.size := by
  obtain ⟨_,ag⟩ := issue.sim
  have ax : regRax s = regRax (r.state j).cpu := ag.regs.gpr ⟨0,by decide⟩
  have si : regRsi s = regRsi (r.state j).cpu := ag.regs.gpr ⟨6,by decide⟩
  exact ⟨congrArg BitVec.toNat (ax.symm.trans issue.number),
    (congrArg BitVec.toNat si.symm).trans issue.len⟩

theorem quietCall (call : Call _root_.Harness.Spec.Runtime.large r.state 0 (k+n))
    (gap : Away r.state 0 (k+n) (k+m)) (i : Nat) (lo : n ≤ i) (hi : i < m) :
    Quiet r (k+i) := by
  apply Quiet.of_inactive
  by_cases first : i = n
  · subst i
    right
    apply Bool.eq_false_iff.mpr
    intro user
    have conflict := (serviceUser_iff.mp user).1
    exact (by decide : (3 : Int) ≠ 0) (conflict.symm.trans call.2.2.1)
  · exact .inl (Bool.eq_false_iff.mpr fun user =>
      gap (k+i) (by omega) (by omega) (serviceUser_iff.mp user))

theorem AtCut.delivery (h : AtCut r k n cfg z) (ok : FramesFromService r t)
    (issue : Sending r (k+n) s f) (seg : Segment cfg z a f)
    (le : n ≤ m) (bound : k+m ≤ t) (gap : Away r.state 0 (k+n) (k+m)) :
    (¬ Bell r (k+n) (k+m) ∧ AtCut r k m cfg z) ∨
    (Bell r (k+n) (k+m) ∧
      AtCut r k m cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z a)) := by
  have recd := h.toRecorded.interval le (quietCall issue.call gap)
  have user : User r.state (k+n) 0 := ⟨issue.call.1,issue.call.2.1⟩
  rcases submissionGap ok user gap (by omega) bound with ⟨no,same⟩ | ⟨bell,x,posted,when,all⟩
  · exact .inl ⟨no,recd,same.trans h.frames⟩
  · obtain ⟨known,sim⟩ := issue.sim
    have packet : x.frame = f :=
      postedFrame (known := known) posted (by rw [when]; exact issue.mapped) (s := s)
        (by rw [when]; exact sim) issue.ptr issue.len seg.high issue.bytes
    refine .inr ⟨bell,recd.internal a seg.enabled seg.internal,?_⟩
    rw [all,packet,h.frames,seg.frames]

theorem AtCut.pending (h : AtCut r k n cfg z) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered t) (first : k = userStart r t) (bound : k+n ≤ t)
    (issue : Sending r (k+n) s f) (seg : Segment cfg z a f)
    (gap : Away r.state 0 (k+n) t) : WireFromTls r t := by
  have endAt : k + (t-k) = t := by omega
  have last : NoBell r (k+(t-k)) t := fun _ lo hi => (by omega)
  rcases h.delivery (_root_.Harness.Proofs.ProcessKernel.frames kernel cov) issue seg
    (m := t-k) (by omega) (by omega) (by rw [endAt]; exact gap) with ⟨_,p⟩ | ⟨_,p⟩
  · exact p.finish kernel cov first (by omega) last
  · exact p.finish kernel cov first (by omega) last

theorem AtCut.returned (h : AtCut r k n cfg z) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered t) (first : k = userStart r t) (bound : k+m ≤ t)
    (issue : Sending r (k+n) s f) (seg : Segment cfg z a f)
    (next : Next r.state 0 (k+n) (k+m))
    (result :
      let ok := regRax (r.state (k+m)).cpu = regRsi (r.state (k+n)).cpu
      (ok → Bell r (k+n) (k+m)) ∧ (Bell r (k+n) (k+m) → ok ∨ NoBell r (k+m) t)) :
    (regRax (r.state (k+m)).cpu ≠ regRsi (r.state (k+n)).cpu ∧ AtCut r k m cfg z) ∨
    (regRax (r.state (k+m)).cpu = regRsi (r.state (k+n)).cpu ∧
      AtCut r k m cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z a)) ∨
    WireFromTls r t := by
  have ord := next.order
  rcases h.delivery (_root_.Harness.Proofs.ProcessKernel.frames kernel cov) issue seg
    (by omega) bound next.away with ⟨no,p⟩ | ⟨bell,p⟩
  · exact .inl ⟨fun success => no (result.1 success),p⟩
  · rcases result.2 bell with ok | stop
    · exact .inr (.inl ⟨ok,p⟩)
    · exact .inr (.inr (p.finish kernel cov first bound stop))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
