import Harness.Proofs.ProcessTransportAppHandshakeTrace
import Harness.Proofs.ProcessTransportAppHandshakeTraceEntry
import Harness.Proofs.ProcessTransportAppHandshakeReturn
import Harness.Proofs.ProcessTransportAppHandshakeStages
import Harness.Proofs.ProcessTransportAppHandshakeOnline
import Harness.Proofs.ProcessTransportAppReadRegularClockSpec
import Harness.Proofs.ProcessAppSendLow
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessServiceCallsAdvance

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PageTable
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open ServiceTrace (Through During)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i n m t : Nat} {z : Socket} {s v root : Slot.CPU}

abbrev RegularCut (r : KernelRun) (k i t : Nat) : Prop :=
  During (Regular r k t) i t ∧ ¬ AtCall r t

structure TraceLink (r : KernelRun) (k i t : Nat) (root : Slot.CPU)
    (n : Nat) (z : Socket) (s : Slot.CPU) : Prop where
  lo : k ≤ n
  first : i ≤ n
  hi : n ≤ t
  before : During (Regular r k t) i n
  kept : NoReset r k i n
  history : PostHistory r k n
  notFill : s.RIP ≠ pcAt 0x90
  here : Boundary r n s
  reach : Reach (AppWalk.config r k) z
  caller : Caller root s

structure TraceLive (r : KernelRun) (k i t : Nat) (root : Slot.CPU)
    (n : Nat) (z : Socket) (s : Slot.CPU) : Prop where
  link : TraceLink r k i t root n z s
  phase : z.phase = .online
  peer : ∃ q, Recv.NetworkAt s (AppWalk.config r k) z q

theorem TraceLive.start (h : TraceLink r k i t root n z s)
    (wait : CloseWait s (AppWalk.config r k) z) : TraceLive r k i t root n z s := by
  obtain ⟨peer,atPeer⟩ := wait.peer
  exact ⟨h,wait.phase,peer,wait.socket,atPeer,wait.route,wait.access⟩

theorem TraceLink.stop (h : TraceLink r k i t root n z s) (cut : RegularCut r k n t) :
    RegularCut r k i t := ⟨h.before.join cut.1,cut.2⟩

theorem traceBacked (run : ServiceTrace.Run r k t) (lo : k ≤ n) (hi : n ≤ t)
    (point : Boundary r n s) : Slot.Backed s.external.ram := by
  have live := run.view.backed 0 n lo (by omega) point.user
  intro x valid
  have h := point.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans h
  have ok := live _ (userByteAddress_in_slot (point.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

theorem TraceLive.keep (h : TraceLive r k i t root n z s) (run : ServiceTrace.Run r k t)
    (le : n ≤ m) (hi : m ≤ t) (steps : During (Regular r k t) n m)
    (low : CleanLow r n m) (out : v.RIP ≠ pcAt 0x90)
    (point : Boundary r m v) (same : SameTransport s v)
    (caller : Caller root v) :
    TraceLive r k i t root m z v := by
  have lo := Nat.le_trans h.link.lo le
  obtain ⟨q,net⟩ := h.peer
  exact ⟨⟨lo,Nat.le_trans h.link.first le,hi,h.link.before.join steps,
      h.link.kept.join h.link.first (NoReset.low low),h.link.history.low le low,
      out,point,h.link.reach,caller⟩,
    h.phase,q,net.preserve h.link.reach same (.backed (traceBacked run lo hi point))⟩

theorem protectedAt {off : Nat} (ip : v.RIP = pcAt off)
    (ok : pcAt off ≠ pcAt 0x49b8 ∧ pcAt off ≠ pcAt 0x1a82 ∧ pcAt off ≠ pcAt 0x18cc := by decide) :
    ProtectedTarget v := by
  unfold ProtectedTarget
  rw [ip]
  exact ⟨ok.1,ok.2.1,fun eq => (ok.2.2 eq).elim⟩

theorem pathEnd (path : AppSend.Unchanged s v) (away : s.RIP ≠ pcAt 0x90) :
    v.RIP ≠ pcAt 0x90 := by
  induction path with
  | nil => exact away
  | cons _ _ target _ ih => exact ih target.1.2

theorem LocalMove.trace (move : LocalMove s v) (run : ServiceTrace.Run r k t)
    (h : TraceLink r k i t root n z s) :
    Through (Regular r k t) (fun j => ¬ AtCall r j) n t fun m =>
      Boundary r m v ∧ Caller root v ∧ CleanLow r n m ∧ v.RIP ≠ pcAt 0x90 := by
  cases move with
  | guard p low path d =>
    apply Through.bind (AppSend.lowPath run h.lo h.hi h.here
      (by rw [p.rip]; exact low) h.notFill path)
    rintro m _ hi _ ⟨point,below⟩
    exact .inr ⟨m,Nat.le_refl _,hi,.empty,point,h.caller.next p d.cont,below,pathEnd path h.notFill⟩
  | connect p edge put d =>
    have write := ProtectedWrite.outside put.change (by decide) (by decide)
    apply Through.bind (AppSend.lowStep run h.lo h.hi h.here edge (by rw [p.rip]; decide) h.notFill write
      (protectedAt put.rip) (fun _ dest => TlsEntrySp.Observation.offset dest put.rip))
    rintro m _ hi _ ⟨_,_,_,_,point,below⟩
    exact .inr ⟨m,Nat.le_refl _,hi,.empty,point,h.caller.next p d,below,by rw [put.rip]; decide⟩
  | @approve a p edge put path sp answer =>
    have write : ProtectedWrite s a :=
      ⟨Code.preserve put.change (by decide) (by decide),.outside put.change (by decide)⟩
    apply Through.bind (AppSend.lowStep run h.lo h.hi h.here edge (by rw [p.rip]; decide) h.notFill write
      (protectedAt put.rip) (fun _ dest => TlsEntrySp.Observation.offset dest put.rip))
    rintro l le hi _ ⟨_,_,_,_,point,first⟩
    have away : a.RIP ≠ pcAt 0x90 := by rw [put.rip]; decide
    apply Through.bind (AppSend.lowPath run (Nat.le_trans h.lo le) hi point
      (by rw [put.rip]; decide) away path)
    rintro m _ mt _ ⟨last,tail⟩
    exact .inr ⟨m,Nat.le_refl _,mt,.empty,last,h.caller.approved sp answer,
      first.join tail,pathEnd path away⟩

theorem TraceLive.move (h : TraceLive r k i t root n z s)
    (run : ServiceTrace.Run r k t) (same : SameTransport s v)
    (move : LocalMove s v) :
    RegularCut r k i t ∨ ∃ m, n ≤ m ∧ TraceLive r k i t root m z v := by
  rcases move.trace run h.link with cut | ⟨m,le,hi,steps,point,caller,low,out⟩
  · exact .inl (h.link.stop cut)
  exact .inr ⟨m,le,h.keep run le hi steps low out point same caller⟩

theorem TraceLive.clock (h : TraceLive r k i t root n z s) (clock : AppRead.RegularClock)
    (run : ServiceTrace.Run r k t) (p : Secure.Setup.State s 0x1587) :
    RegularCut r k i t ∨ ∃ m v, n < m ∧ TraceLive r k i t root m z v ∧
      Secure.Setup.State v 0x158c ∧ Secure.Setup.Saved s v := by
  obtain ⟨x,c,edge⟩ := clockCall p
  rcases clock (d := 2) run h.link.lo h.link.hi h.link.here p.toFrame c edge
      (by rw [h.link.caller.sp]; decide) (by decide) (by decide) (by decide) with
    cut | ⟨m,le,hi,steps,lt,a,b,v,value,point,_,_,_,back,low⟩
  · exact .inl (h.link.stop cut)
  obtain ⟨q,d,same⟩ := clockResume p back
  exact .inr ⟨m,v,lt,h.keep run le hi steps low (by rw [q.rip]; decide)
    point same (h.link.caller.next p d.cont),q,d⟩

theorem regularReturn : RegularReturn := by
  intro r k i t z s root run lo hi point reach frame upper sp
  obtain ⟨v,path,kept,stack,answer⟩ := epiloguePath frame (by rw [sp]; decide) upper
  rcases AppSend.lowPath run lo hi point (by rw [frame.rip]; decide)
      (by rw [frame.rip]; decide) path.unchanged with
    cut | ⟨l,le,lt,steps,last,low⟩
  · exact .inl cut
  exact .inr ⟨l,le,lt,steps,v,last,reach,path.toAt,kept,stack,path.mem,answer,NoReset.low low,low⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
