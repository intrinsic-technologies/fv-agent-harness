import Harness.Proofs.ServiceHighPostStack
import Harness.Proofs.AppWalkPost
import Harness.Proofs.HighHttpSpec
import Harness.Proofs.ProcessTransportAppFinishRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Http.Cpu
open Secure (startedAddr connectedAddr globalEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s u v t root : Slot.CPU} {raw : Bytes} {z y : Socket}

structure ToClean (root s : Slot.CPU) (raw : Bytes) : Prop where
  frame : PostFrame root s (pcAt 0x4aed) 0x1b5f
  change : Binary.Change root s Secure.dataStart (stackPtr root).toNat
  fixed : Http.Cpu.Fixed root s
  keep : ∀ a : Word, 0x100166691 ≤ a.toNat → a.toNat < 0x100fe7db0 →
    PhysicalMemory.read s.external a = PhysicalMemory.read root.external a
  answer : dword s 3 = BitVec.ofNat 32 raw.length
  bytes : Resident s.external rawPtr raw
  bound : raw.length ≤ 0x400000

theorem ToClean.failed (q : PostFrame root s (pcAt 0x4aed) 0x1b5f)
    (d : PostDelta root s (stackPtr root).toNat) (zero : dword s 3 = 0) :
    ToClean root s [] :=
  ⟨q,d.change,d.fixed,fun a lo hi => d.keep a (Nat.le_trans (by decide) lo)
    (Nat.lt_trans hi (by decide)),zero,fun j lt => (Nat.not_lt_zero j lt).elim,by decide⟩

theorem ToClean.parsed (q : PostFrame root t (pcAt 0x4aed) 0x1b5f)
    (d : PostDelta root s (stackPtr root).toNat) (result : HighHttp.Result s u raw)
    (path : CertPath u t 0x1b5f) (ans : dword t 3 = dword u 0)
    (le : (stackPtr s).toNat ≤ (stackPtr root).toNat) : ToClean root t raw := by
  refine ⟨q,(d.change.then (result.delta.widen le).change).then (.still path.mem),
    (d.fixed.join result.delta.fixed).join (.same path.mem),?_,ans.trans result.answer,
    by rw [path.mem]; exact result.bytes,result.bound⟩
  intro a lo hi
  rw [path.mem,result.delta.keep a lo hi]
  exact d.keep a (Nat.le_trans (by decide) lo) (Nat.lt_trans hi (by decide))

private theorem cleanArena (w : AfterErases s v u) (f : AppFinish.Done u t z y)
    (arena : ArenaReady s) : Secure.ZeroArena t.external := by
  have flag : memLoad u.external startedAddr 8 = memLoad s.external startedAddr 8 :=
    loadBefore w.patch.change _ _ (by decide) (by decide)
  by_cases live : memLoad u.external startedAddr 8 = 1
  · exact (f.scrub live).2.2.2
  have clean := arena.resolve_left (fun started => live (flag.trans started))
  rw [(f.skip live).1]
  intro j lt
  rw [w.patch.change.other]
  · exact clean j lt
  left
  change _ < 0x10016067c
  change j < 0x100000 at lt
  rw [bump,BitVec.toNat_add_of_lt] <;>
    simp only [show Secure.arenaAddr.toNat = 0x100060130 by rfl,BitVec.toNat_ofNat] <;> omega

private theorem idleSocket (before : SocketAt s z) (idle : z.phase = .idle)
    (same : t.external = s.external) : SocketAt t z := by
  refine ⟨by rw [same]; exact before.tx,?_,fun ne => (ne idle).elim,fun ne => (ne idle).elim,
    fun h => ?_,fun h => ?_⟩
  · unfold StateAt
    rw [same]
    exact before.state
  · simp [idle] at h
  · simp [idle] at h

theorem ToClean.finishWith {exit : Slot.CPU → Slot.CPU → Prop}
    (leave : ∀ {a origin : Slot.CPU}, At a 0x1b97 →
      stackPtr a + 0x5a8 + 48 = stackPtr origin →
      floor ≤ (stackPtr a + 0x5a8).toNat →
      Upper a (stackPtr a + 0x5a8) (slots origin (pcAt 0x4aed)) →
      ∃ b, Left origin a b (pcAt 0x4aed) ∧ exit a b)
    (q : ToClean root s raw) (arena : ArenaReady s)
    (again : raw ≠ [] → memLoad s.external startedAddr 8 = 1 ∧
      memLoad s.external connectedAddr 8 = 1)
    (w : AfterErases s v u) (f : AppFinish.Done u t z y) :
    ∃ b, exit t b ∧ AppWalk.PostReturn root b y raw := by
  have p := q.frame.cleanup
  have dist := w.distance
  have here : At t 0x1b97 :=
    ⟨w.point.toFrame.next f.delta.change (by decide),f.ready,w.point.wide,f.rip⟩
  have sp : stackPtr t = stackPtr s := by
    rw [f.sp,w.path.finish.sp,pushAddr,BitVec.sub_add_cancel,w.path.rsp]
  have change : Binary.Change s t Secure.dataStart ((stackPtr s).toNat + 1408) :=
    (w.patch.change.expand (by decide) (Nat.le_refl _)).then
      (f.delta.change.expand (Nat.le_refl _) (by omega))
  have kept : ∀ a, Application a →
      PhysicalMemory.read t.external a = PhysicalMemory.read s.external a :=
    fun a ha => (f.delta.keep a (.inl ⟨Nat.le_trans (by decide) ha.1,ha.2⟩)).trans
      (w.patch.kept a ha)
  have wiped : Resident t.external (stackBuf s) (List.replicate 1408 0) := by
    apply f.delta.change.higher w.path.header
    · rw [← p.aligned]; omega
    · rw [List.length_replicate]; exact p.header.bound
  have lo := p.point.bank.free.low
  have slot := q.frame.slotAddr
  obtain ⟨b,ret,walk⟩ := leave (origin := root) here
    (by rw [sp]; exact q.frame.ptr) (by rw [sp]; omega)
    (by rw [sp]; exact q.frame.upper.move change (by omega))
  have size := q.frame.dist
  have regs := thenKept w.path.saved f.kept
  have small : raw.length < 2^32 := Nat.lt_of_le_of_lt q.bound (by decide)
  refine ⟨b,walk,⟨⟨ret.ready,ret.target,ret.rsp,ret.saved,?_,q.bound,?_,
    (q.change.then (change.expand (Nat.le_refl _) (by omega))).then (.still ret.same),
    ((q.fixed.join w.patch.fixed).join (.tls f.delta)).join (.same ret.same),?_,?_,?_,?_,?_⟩,?_⟩⟩
  · rw [ret.result,regs.d 3 (by decide),q.answer]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · intro j lt
    have bound := q.bound
    have addr : (bump rawPtr j).toNat = 0x100fe7db0 + j := by
      rw [bump,BitVec.toNat_add_of_lt] <;>
        simp only [show rawPtr.toNat = 0x100fe7db0 by rfl,BitVec.toNat_ofNat] <;> omega
    rw [ret.same,kept _ (by unfold Application; omega)]
    exact q.bytes j lt
  · intro x l r
    rw [ret.same,kept x ⟨l,Nat.lt_trans r (by decide)⟩]
    exact q.keep x l r
  · rw [ret.same,← q.frame.sp,q.frame.aligned]; exact wiped
  · rw [ret.same]
    exact f.delta.resident w.path.input (by decide) (by rw [List.length_replicate]; decide)
  · rw [ret.same]
    exact f.delta.resident w.path.line (by decide) (by rw [List.length_replicate]; decide)
  · intro _
    rw [ret.same]
    exact cleanArena w f arena
  · intro nonempty
    obtain ⟨started,connected⟩ := again nonempty
    have live := (loadBefore w.patch.change startedAddr 8 (by decide) (by decide)).trans started
    have online := (loadBefore w.patch.change connectedAddr 8 (by decide) (by decide)).trans connected
    obtain ⟨sock,idle⟩ := f.reuse live online
    exact ⟨idleSocket sock idle ret.same,idle,by rw [ret.same]; exact f.scrub live⟩

theorem ToClean.finish (q : ToClean root s raw) (arena : ArenaReady s)
    (again : raw ≠ [] → memLoad s.external startedAddr 8 = 1 ∧
      memLoad s.external connectedAddr 8 = 1)
    (w : AfterErases s v u) (f : AppFinish.Done u t z y) :
    ∃ b, CertWalk t b ∧ AppWalk.PostReturn root b y raw :=
  ToClean.finishWith (exit := CertWalk) (fun {_ origin} h ptr lo up =>
    HighPost.epilogue (root := origin) h ptr lo up)
    q arena again w f

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
