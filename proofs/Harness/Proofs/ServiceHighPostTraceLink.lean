import Harness.Proofs.ServiceHighPostTraceSpec
import Harness.Proofs.ServiceHighPostPrivateSpec
import Harness.Proofs.ServiceHighPostCleanup
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessScrubClean
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportAppEntryTrace
import Harness.Proofs.AppWalkTraceStart
import Harness.Proofs.HighMainRejectProtectedSpec
import Harness.Proofs.ProcessTransportCursorSession

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall CertQuiet protectedCleanThrough)
open Kernel.Spec.Guarantees.ProcessView (User)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open Secure (globalEnd startedAddr connectedAddr verifiedAddr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

abbrev Prefix (r : KernelRun) (k i t : Nat) (Q : Nat → Prop) :=
  ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t Q

def Outcome (r : KernelRun) (k n i t : Nat) (root : Slot.CPU) : Prop :=
  Prefix r k i t fun l => ∃ j u y raw, n ≤ j ∧ j+1 = l ∧ User r.state j 0 ∧
    Boundary r l u ∧ Reach (AppWalk.config r k) y ∧ AppWalk.PostReturn root u y raw

structure Endpoints : Prop where
  push : ∀ {r : KernelRun} {k i t : Nat} {s a : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Saved s 0x1a82 6 [pcAt 0x4aed] → stackPtr s = 0x103feff58 →
    Pushed s a 0x1a83 (gpr s 5) → Prefix r k i t fun l => Boundary r l a
  ret : ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    ProtectedWalk s u → s.RIP ≠ u.RIP → u.RIP = pcAt 0x4aed →
    Prefix r k i t fun l => ∃ j, i ≤ j ∧ j+1 = l ∧ User r.state j 0 ∧ Boundary r l u

structure Routines : Prop where
  edges : Endpoints
  quiet : CertQuiet
  entry : PrivateEntry
  moves : PrivateMoves
  header : PrivateHeader
  leave : PrivateReturn
  start : AppWalk.TraceStart
  turn : AppEntry.TurnThrough
  send : TraceSend
  response : TraceResponse
  erase : HighMain.ProtectedPostErases
  finish : TraceFinish

structure Setup (r : KernelRun) (k t : Nat) (root : Slot.CPU) : Prop where
  run : ServiceTrace.Run r k t
  keyed : Main.bootKey r k ≠ none
  stack : stackPtr root = 0x103feff58

structure Current (r : KernelRun) (k n i t : Nat) (z : Socket) (s : Slot.CPU) : Prop where
  lo : k ≤ i
  prior : n ≤ i
  hi : i ≤ t
  here : Boundary r i s
  reach : Reach (AppWalk.config r k) z

structure Online (r : KernelRun) (k : Nat) (z : Socket) (peer : Peer) (s : Slot.CPU) : Prop where
  phase : z.phase = .online
  net : Recv.NetworkAt s (AppWalk.config r k) z peer
  started : memLoad s.external startedAddr 8 = 1
  connected : memLoad s.external connectedAddr 8 = 1

structure Finishable (r : KernelRun) (k : Nat) (z : Socket) (s : Slot.CPU) (raw : Bytes) : Prop where
  arena : ArenaReady s
  verified : memLoad s.external verifiedAddr 8 = 1 → memLoad s.external connectedAddr 8 = 1
  live : memLoad s.external connectedAddr 8 = 1 →
    z.phase = .online ∧ ∃ peer, Recv.NetworkAt s (AppWalk.config r k) z peer
  again : raw ≠ [] → memLoad s.external startedAddr 8 = 1 ∧ memLoad s.external connectedAddr 8 = 1

variable {r : KernelRun} {k n i j m t pc : Nat}
  {s u v root : Slot.CPU} {z y : Socket} {peer other : Peer} {raw : Bytes}

theorem Setup.callee (p : Setup r k t root) (q : PostFrame root s (pcAt 0x4aed) pc)
    (dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat) : stackPtr u = 0x103fef978 := by
  have size := q.dist
  rw [p.stack] at size
  change _ + 1496 = 0x103feff58 at size
  apply BitVec.eq_of_toNat_eq
  change _ = 0x103fef978
  omega

theorem Current.next (h : Current r k n i t z s) (lo : i ≤ j) (hi : j ≤ t)
    (here : Boundary r j u) (reach : Reach (AppWalk.config r k) y) : Current r k n j t y u :=
  ⟨Nat.le_trans h.lo lo,Nat.le_trans h.prior lo,hi,here,reach⟩

theorem Current.walk (h : Current r k n i t z s) (rt : Routines)
    (p : Setup r k t root) (path : CleanProtectedWalk s u) (ip : u.RIP = pcAt pc)
    (low : pc < 0x4c6e := by decide) :
    Prefix r k i t fun j => Current r k n j t z u ∧ CleanLow r i j := by
  rcases protectedCleanThrough ServiceTrace.advanceThrough rt.quiet p.run.horizon p.run.view
    p.run.forms path h.lo h.hi h.here (fun {_} dest => TlsEntrySp.Observation.offset dest ip low)
      with ⟨steps,last⟩ | ⟨j,lo,hi,steps,here⟩
  · exact .inl ⟨fun a ia atCut => (steps a ia atCut).1,last⟩
  exact .inr ⟨j,lo,hi,fun a ia aj => (steps a ia aj).1,h.next lo hi here h.reach,
    fun a ia aj => (steps a ia aj).2⟩

theorem Online.finishable (h : Online r k z peer s) : Finishable r k z s raw :=
  ⟨.inl h.started,fun _ => h.connected,fun _ => ⟨h.phase,peer,h.net⟩,
    fun _ => ⟨h.started,h.connected⟩⟩

theorem Finishable.failedStart (h : AppWalk.TraceStarted r k z s u false) :
    Finishable r k z u [] := by
  rcases h.connection with ⟨_,offline,arena⟩ | ⟨up,started,live⟩
  · have impossible : (0 : BitVec 8) ≠ 1 := by decide
    exact ⟨arena,fun one => (impossible (h.verified.symm.trans one)).elim,
      fun one => (impossible (offline.symm.trans one)).elim,fun ne => (ne rfl).elim⟩
  exact ⟨.inl started,fun _ => up,fun _ => live,fun _ => ⟨started,up⟩⟩

theorem Online.restart (h : Online r k z peer s)
    (phase : y.phase = .online) (net : Recv.NetworkAt u (AppWalk.config r k) y other)
    (flags : Secure.SameFlags s u) : Online r k y other u :=
  ⟨phase,net,(flags.byte (.inr (.inr rfl))).trans h.started,
    (flags.byte (.inr (.inl rfl))).trans h.connected⟩

theorem Online.advance (h : Online r k z peer s) (reach : Reach (AppWalk.config r k) z)
    {lo hi : Nat} (change : Binary.Change s u lo hi) (above : globalEnd ≤ lo) :
    Online r k z peer u :=
  h.restart h.phase (h.net.above reach change (Nat.le_trans (by decide) above))
    (Secure.flags_stack change above)

theorem close (rt : Routines) (p : Setup r k t root) (c : Current r k n i t z s)
    (h : Finishable r k z s raw)
    (history : memLoad s.external connectedAddr 8 = 1 → ActiveSetup r k i)
    (allocator : memLoad s.external startedAddr 8 = 1 → ArenaBefore r k i)
    (prior : memLoad s.external startedAddr 8 = 1 → PostHistory r k i)
    (path : ProtectedPath (zone := SiteScope.noFill) s v 0x1b5f)
    (q : ToClean root v raw) : Outcome r k n i t root := by
  obtain ⟨a,b,w,erase⟩ := rt.erase q.frame.cleanup
  have mem := (ProtectedPath.forget (zone := SiteScope.noFill) path).mem
  have guarded := ProtectedPath.safe (zone := SiteScope.noFill) path
  apply ServiceTrace.Through.bind (c.walk rt p (CleanProtectedWalk.join guarded erase) w.point.rip)
  rintro j ij _ _ ⟨next,low⟩
  have connected : memLoad b.external connectedAddr 8 = memLoad s.external connectedAddr 8 := by
    rw [loadBefore w.patch.change connectedAddr 8 (by decide) (by decide),mem]
  have started : memLoad b.external startedAddr 8 = memLoad s.external startedAddr 8 := by
    rw [loadBefore w.patch.change startedAddr 8 (by decide) (by decide),mem]
  have verified : memLoad b.external verifiedAddr 8 = memLoad s.external verifiedAddr 8 := by
    rw [loadBefore w.patch.change verifiedAddr 8 (by decide) (by decide),mem]
  have live : memLoad b.external connectedAddr 8 = 1 →
      z.phase = .online ∧ ∃ peer, Recv.NetworkAt b (AppWalk.config r k) z peer := by
    intro up
    obtain ⟨phase,peer,net⟩ := h.live (connected.symm.trans up)
    exact ⟨phase,peer,net.above next.reach ((Binary.Change.still mem).then w.patch.change)
      (by decide)⟩
  have sp := p.callee q.frame w.distance
  apply ServiceTrace.Through.bind (rt.finish p.run next.lo next.hi next.here next.reach
    p.keyed w.point (by rw [sp]; decide)
    (fun ok => connected.trans (h.verified (verified.symm.trans ok))) live sp
    (fun up => (history (connected.symm.trans up)).advance ij (NoReset.low low))
    (fun flag => (allocator (started.symm.trans flag)).mono ij)
    (fun flag => PostHistory.low (prior (started.symm.trans flag)) ij low))
  rintro l jl lt _ ⟨y,d,here,reach,finished⟩
  obtain ⟨out,ret,result⟩ := ToClean.finishWith (exit := ProtectedWalk) rt.leave q
    (by unfold ArenaReady; rw [mem]; exact h.arena) (by rw [mem]; exact h.again) w finished
  apply ServiceTrace.Through.bind (rt.edges.ret p.run (Nat.le_trans next.lo jl) lt here ret
    (by rw [finished.rip,result.rip]; decide) result.rip)
  rintro m _ mt _ ⟨a,la,eq,user,last⟩
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,a,out,y,raw,Nat.le_trans next.prior (Nat.le_trans jl la),
    eq,user,last,reach,result⟩

theorem reject (rt : Routines) (p : Setup r k t root) (c : Current r k n i t z s)
    (h : Finishable r k z s [])
    (history : memLoad s.external connectedAddr 8 = 1 → ActiveSetup r k i)
    (allocator : memLoad s.external startedAddr 8 = 1 → ArenaBefore r k i)
    (prior : memLoad s.external startedAddr 8 = 1 → PostHistory r k i)
    (q : PostFrame root s (pcAt 0x4aed) pc)
    (delta : PostDelta root s (stackPtr root).toNat)
    (site : pc = 0x1af5 ∨ pc = 0x1b00 ∨ pc = 0x1bbb ∨ pc = 0x1bca)
    (no : dword s 0 = 0) (zero : pc ≠ 0x1af5 → gpr s 3 = 0) : Outcome r k n i t root := by
  obtain ⟨v,path,frame,ans⟩ := rt.moves.failed q site no zero
  have mem := (ProtectedPath.forget (zone := SiteScope.noFill) path).mem
  exact close rt p c h history allocator prior path
    (.failed frame (delta.join (.tls (.same mem))) ans)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
