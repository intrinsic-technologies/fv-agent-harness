import Harness.Proofs.ServiceDestinationWords
import Harness.Proofs.ProcessTransportConnectAccess
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.ServiceSecureSetup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Deployment (middleWord lastWord routerPrefix)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open JobChannel.Network.Fixture Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] {s t : X86.State σ}
    {nic : MacAddr} {x : Word} {a : Word}

private theorem wordField {m : σ} {v : Word} {w : Nat} {out : BitVec w}
    (h : memLoad m a 64 = v) (off : Nat) (dest : x = bump a off)
    (bits : w % 8 = 0) (bound : off + w/8 ≤ 8)
    (eq : ∀ i : Fin (w/8), storedByte v (off+i.val) = storedByte out i.val) :
    memLoad m x w = out := by
  apply memLoad_eq_of_memByte bits
  intro i lt
  change memByte m (bump x i) = _
  rw [dest,← bump_add]
  exact (storedByte_memLoad m a (n := 64) (off+i) (by change off+i < 8; omega)).symm.trans
    (by rw [h]; exact eq ⟨i,lt⟩)

variable [Bindings] [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

private theorem macBytes (r : DataReadable t x 6) {bs : Bytes} (len : bs.length = 6)
    (bytes : ∀ i (lt : i < bs.length), memByte t.external (bump x i) = bs[i]) :
    Resident t.external x bs := by
  intro i lt
  have ok : (PhysicalMemory.read t.external (bump x i)).isSome :=
    DataModel.accessible_present r.mem i (by omega)
  rw [← bytes i lt,memByte]
  cases h : PhysicalMemory.read t.external (bump x i) with
  | none => simp [h] at ok
  | some b => rfl

theorem ConfigCopied.route (h : ConfigCopied s t (gpr s 7)) (a : GlobalAccess t)
    (dest : Secure.Destination s) (hw : Resident s.external accessAddr (mac nic)) :
    SendRoute t { _root_.Harness.Spec.Deployment.destination.filter with nicMac := nic } := by
  obtain ⟨⟨bs,src,len,installed⟩,first,second,last⟩ := dest
  have bsEq : bs = mac nic := by
    apply List.ext_getElem len
    intro i l r
    exact Option.some.inj ((src.data i l).symm.trans (hw i r))
  subst bs
  have w0 : memLoad t.external config 64 = memLoad s.external (gpr s 7) 64 := h.first
  have w1 : memLoad t.external (config+8) 64 = middleWord :=
    h.second.trans second
  have w2 : memLoad t.external (config+16) 64 = lastWord :=
    h.third.trans last
  refine ⟨?_,?_,wordField w1 4 rfl (by decide) (by decide) ?_,
    wordField w2 0 rfl (by decide) (by decide) ?_,
    wordField w2 4 rfl (by decide) (by decide) ?_⟩
  · change Resident t.external (config+6) (mac _root_.Harness.Spec.Deployment.destination.router)
    apply macBytes (a.read (by decide)) rfl
    intro i lt
    change i < 6 at lt
    have left (j : Nat) (lt : j < 2) :
        memByte t.external (bump (config+6) j) = storedByte routerPrefix j := by
      change memByte t.external (bump (bump config 6) j) = _
      rw [← bump_add]
      have e := memByte_of_memLoad_eq w0 (6+j) (by change 6+j < 8; omega)
      refine e.trans ?_
      change memByte s.external (bump (gpr s 7) (6+j)) = _
      rw [bump_add]
      exact (storedByte_memLoad s.external (gpr s 7+6) (n := 16) j lt).symm.trans (by rw [first])
    have right (j : Nat) (lt : j < 4) :
        memByte t.external (bump (config+8) j) = storedByte middleWord j :=
      (storedByte_memLoad t.external (config+8) (n := 64) j
        (by change j < 8; omega)).symm.trans (by rw [w1])
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (left 0 (by decide)).trans _root_.Harness.Proofs.DeploymentBytes.router0
    · exact (left 1 (by decide)).trans _root_.Harness.Proofs.DeploymentBytes.router1
    · exact (right 0 (by decide)).trans _root_.Harness.Proofs.DeploymentBytes.router2
    · exact (right 1 (by decide)).trans _root_.Harness.Proofs.DeploymentBytes.router3
    · exact (right 2 (by decide)).trans _root_.Harness.Proofs.DeploymentBytes.router4
    · exact (right 3 (by decide)).trans _root_.Harness.Proofs.DeploymentBytes.router5
  · change Resident t.external config (mac nic)
    apply macBytes (a.read (by decide)) rfl
    intro i lt
    refine (memByte_of_memLoad_eq w0 i (by change i < 6 at lt; change i < 8; omega)).trans ?_
    change (PhysicalMemory.read s.external (bump (gpr s 7) i)).getD 0 = _
    rw [installed i lt]; rfl
  · exact _root_.Harness.Proofs.DeploymentBytes.localAddress
  · exact _root_.Harness.Proofs.DeploymentBytes.peerAddress
  · exact _root_.Harness.Proofs.DeploymentBytes.peerPort

theorem setupRoute [StackModel σ] [Separate σ] (p : Fr s 0x27d 1 [pcAt 0x155e])
    (a : GlobalAccess s) (above : (stackPtr s).toNat ≤ (gpr s 7).toNat)
    (r0 : DataReadable s (gpr s 7) 8) (r8 : DataReadable s (gpr s 7+8) 8)
    (r16 : DataReadable s (gpr s 7+16) 8) (dest : Secure.Destination s)
    (hw : Resident s.external accessAddr (mac nic)) :
    ∃ t, SetupResult s t ∧ CertWalk s t ∧ t.RIP = pcAt 0x155e ∧ GlobalAccess t ∧
      SendRoute t { _root_.Harness.Spec.Deployment.destination.filter with nicMac := nic } := by
  obtain ⟨t,r⟩ := netSetup p (Nat.lt_of_lt_of_le (by decide) p.wide) (a.config r0 r8 r16) above
  obtain ⟨u,du,dt⟩ := r.writes
  have access := (a.keep du).keep dt
  exact ⟨t,r,r.cert p.bank.top,r.rip.trans p.bank.top,access,r.copied.route access dest hw⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
