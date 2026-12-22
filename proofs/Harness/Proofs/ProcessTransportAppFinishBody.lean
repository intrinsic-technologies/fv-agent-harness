import Harness.Proofs.ProcessTransportAppFinishDriver
import Harness.Proofs.ProcessTransportBioProjection

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

variable {a : Mode}

theorem preserveWait (h : CloseWait s cfg z) {lo hi : Nat}
    (change : Binary.Change s u lo hi) (same : SameTransport s u) : CloseWait u cfg z := by
  obtain ⟨peer,hp⟩ := h.peer
  exact ⟨⟨h.access.keep change,h.route.preserve same,
    h.socket.preserve h.reach.tracked.valid.1 same,h.reach⟩,h.phase,peer,hp.preserve same⟩

structure Selected (s u : Slot.CPU) (y : Socket) : Prop where
  sp : stackPtr u = stackPtr s
  delta : Delta s u (stackPtr s).toNat
  kept : Kept s u
  verified : PhysicalMemory.read u.external verifiedAddr = some 0
  idle : memLoad s.external connectedAddr 8 = 1 → SocketAt u y ∧ y.phase = .idle

theorem Driver.select (d : Driver a cfg) (link : a.visit n z s)
    (p : Point s 0x1863 6 vs) (room : globalEnd + 320 ≤ (stackPtr s).toNat)
    (online : memLoad s.external connectedAddr 8 = 1 → CloseWait s cfg z) (addr : a.frame s) :
    a.cut ∨ ∃ m y u, n < m ∧ a.visit m y u ∧ Point u 0x1878 6 vs ∧ Selected s u y := by
  obtain ⟨u,q,walk,g,verified,ch⟩ := chooseClose p
  have diff : s.RIP ≠ u.RIP := by rw [p.rip,q.rip]; split <;> decide
  rcases d.ordinary link walk diff with cut | ⟨i,lt,next⟩
  · exact .inl cut
  have step := Delta.flag ch (.inl rfl) p.top
  have sp : stackPtr u = stackPtr s := congrFun g 4
  have keep : Kept s u := fun j _ => congrFun g j
  split at q
  · rename_i yes
    have wait := preserveWait (online yes) ch (SameTransport.above ch (by decide))
    rcases d.close next q (by rw [sp]; exact room) wait (a.move addr sp) with
      cut | ⟨m,y,v,later,last,sock,idle,pv,save⟩
    · exact .inl cut
    exact .inr ⟨m,y,v,Nat.lt_trans lt later,last,pv,save.sp.trans sp,
      step.join (sp ▸ save.delta),thenKept keep save.kept,
      (save.flags _ (.inl rfl)).trans verified,fun _ => ⟨sock,idle⟩⟩
  · rename_i no
    exact .inr ⟨i,z,u,lt,next,q,sp,step,keep,verified,fun eq => (no eq).elim⟩

structure Cleared (s u : Slot.CPU) (y : Socket) : Prop where
  sp : stackPtr u = stackPtr s
  delta : Delta s u (stackPtr s).toNat
  kept : ∀ j ∈ preserved, j ≠ 3 → gpr u j = gpr s j
  scrub : Scrubbed u.external
  idle : memLoad s.external connectedAddr 8 = 1 → SocketAt u y ∧ y.phase = .idle

theorem Driver.cleanup (d : Driver a cfg) (link : a.visit n z s)
    (p : Point s 0x1863 6 vs) (room : globalEnd + 320 ≤ (stackPtr s).toNat)
    (online : memLoad s.external connectedAddr 8 = 1 → CloseWait s cfg z) (addr : a.frame s) :
    a.cut ∨ ∃ m y u, n < m ∧ a.visit m y u ∧ Point u 0x18c5 6 vs ∧ Cleared s u y := by
  rcases d.select link p room online addr with cut | ⟨i,y,b,li,ib,pb,first⟩
  · exact .inl cut
  obtain ⟨c,pc,wc,spc,zero,keep,connected,dc⟩ := afterClose pb
  rcases d.ordinary ib wc (by rw [pb.rip,pc.rip]; decide) with cut | ⟨j,lj,jc⟩
  · exact .inl cut
  rcases d.dispose jc pc (a.move addr (spc.trans first.sp)) with cut | ⟨l,e,ll,le,pe,he,same,arena⟩
  · exact .inl cut
  obtain ⟨u,pu,wu,gu,started,du⟩ := AppFinish.clearStarted pe
    ((he.kept 3 (by decide)).trans zero)
  rcases d.ordinary le wu (by rw [pe.rip,pu.rip]; decide) with cut | ⟨m,lm,last⟩
  · exact .inl cut
  have sp := spc.trans first.sp
  have spe := he.sp.trans sp
  have delta := (first.delta.join (Delta.flag dc (.inr (.inl rfl)) p.top)).join
    (sp ▸ he.delta)
  refine .inr ⟨m,y,u,by omega,last,pu,(congrFun gu 4).trans spe,
    delta.join (Delta.flag du (.inr (.inr rfl)) p.top),?_,⟨?_,?_,started,?_⟩,?_⟩
  · intro j hj ne
    rw [gu,he.kept j hj,keep j hj ne,first.kept j hj]
  · rw [du.other _ (by decide),he.flags _ (.inl rfl),dc.other _ (by decide),first.verified]
  · rw [du.other _ (by decide),he.flags _ (.inr (.inl rfl)),connected]
  · intro i hi
    rw [du.other _ (.inr ?_)]
    · exact arena i hi
    · change 0x10006012c + 1 ≤ (bump arenaAddr i).toNat
      change i < 0x100000 at hi
      rw [bump,BitVec.toNat_add_of_lt] <;>
        simp only [show arenaAddr.toNat = 0x100060130 by rfl,BitVec.toNat_ofNat] <;> omega
  · intro yes
    obtain ⟨sock,idle⟩ := first.idle yes
    have transport := ((SameTransport.above dc (by decide)).trans same).trans
      (SameTransport.above du (by decide))
    exact ⟨sock.preserve (d.reach last).tracked.valid.1 transport,idle⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
