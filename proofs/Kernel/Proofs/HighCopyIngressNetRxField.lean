import Kernel.Proofs.HighCopyIngressNetRxTrack
import Kernel.Proofs.NetRunRxRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (cqBase)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (cq_low)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i h off bits len : Nat} {pc : Addr} {o : StepObs}
  {code : List UInt8} {dst : BitVec 5} {am : AddrMode}

def CqField (off bits : Nat) : Prop :=
  off + bits/8 ≤ 8 ∨ 12 ≤ off ∧ off + bits/8 ≤ 16

abbrev cqAddr (h off : Nat) : Addr := bump (cqBase h) + bump off

abbrev cqFetch (h off : Nat) (code : List UInt8) (len bits : Nat)
    (dst : BitVec 5) (am : AddrMode) :=
  IngressFilter.fetch (cqAddr h off) code len bits dst am

omit [Kernel.Proofs.NetworkConfig] in
theorem CqField.inside (ok : CqField off bits) (h : Nat) :
    Inside Direct.FlowCert.Dma (cqAddr h off) (bits/8) := by
  unfold CqField at ok
  exact NetRun.Rx.entry h off _ (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem CqField.publicByte (ok : CqField off bits) (h j : Nat) (hj : j < bits/8) :
    ¬ RunIngress.Excluded (cqAddr h off + bump j) := by
  unfold CqField at ok
  rw [cqAddr,BitVec.add_assoc,bump_add,bump_add]
  exact RunIngress.cq_public h (off+j) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem CqField.publicRead (ok : CqField off bits) (h : Nat) :
    Direct.HighCert.Public w (cqFetch h off code len bits dst am) := by
  intro hw x m fr g
  have outside : Inside (fun q => ¬ w.inPayload 3 q) (cqAddr h off) (bits/8) := by
    apply (ok.inside h).mono
    intro q dma
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
    rw [payload_iff hw]
    omega
  change IngressFilter.Low x.ram (x.ea am len) (cqAddr h off) (bits/8) at g
  refine ⟨⟨g.eq,g.bounds,?_⟩,fun _ => ?_⟩
  · intro j hj
    change (peek m (cqAddr h off + BitVec.ofNat 64 j)).isSome = true
    rw [fr _ (outside.byte j hj)]
    exact g.present j hj
  · simp only [cqFetch,IngressFilter.fetch,View.put,fr.load (n := bits) outside]

omit [Kernel.Proofs.NetworkConfig] in
theorem CqField.privateRead (ok : CqField off bits) (h : Nat) (x : View) :
    SysTransition.PrivateLocal (cqFetch h off code len bits dst am) x := by
  intro m fr g
  change IngressFilter.Low x.ram (x.ea am len) (cqAddr h off) (bits/8) at g
  have outside : ∀ j, j < bits/8 →
      ¬ Kernel.Spec.PageTable.privatePage.contains (cqAddr h off + bump j) := by
    intro j hj
    apply SysTransition.low_private
    unfold CqField at ok
    rw [cqAddr,BitVec.add_assoc,bump_add]
    exact cq_low h (off+j) (by omega)
  have rd := SysTransition.load_private (n := bits) outside fr
  refine ⟨⟨g.eq,g.bounds,fun j hj => (fr _ (outside j hj)) ▸ g.present j hj⟩,fun _ => ?_⟩
  simp only [cqFetch,IngressFilter.fetch,View.put,rd]

omit [Kernel.Proofs.NetworkConfig] in
theorem cqSite (D : Addr → Prop)
    (load : NicAdmin.LoadSite pc (Direct.NicAdmin.load code len bits dst am))
    (ok : HighCert.Verified (cqFetch h off code len bits dst am))
    (stable : ∀ j < bits/8, D (cqAddr h off + bump j)) :
    HighCert.Site D pc (cqFetch h off code len bits dst am) :=
  ⟨ok,IngressFilter.fetch_local _ _ _ _ _ fun j hj _ => stable j hj,load.bytes,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem cqGuard (ok : CqField off bits) (ready : HighCert.Ready w e a)
    (addr : (view a).ea am len = cqAddr h off) :
    (cqFetch h off code len bits dst am).guard (view a) := by
  change IngressFilter.Low a.cpu.external ((view a).ea am len) (cqAddr h off) (bits/8)
  exact ⟨addr,(ok.inside h).mono (fun _ hp => .inr (.inr (.inl hp))),
    fun j hj => ready.aperture _ ((ok.inside h).byte j hj)⟩

theorem cqParts (ok : CqField off bits)
    (load : NicAdmin.LoadSite pc (Direct.NicAdmin.load code len bits dst am))
    (verified : HighCert.Verified (cqFetch h off code len bits dst am))
    (s : NetRun.Sampled w e sig pc (cqFetch h off code len bits dst am) i a c o)
    (seg : Segments a) : SecureParts w e sig b i a c o := by
  let D := fun q => ¬ RunIngress.Excluded q
  have site := cqSite D load verified (ok.publicByte h)
  have wit : HighCert.Witness D (fun _ _ => False) w e sig i a c o (view a) pc
      (cqFetch h off code len bits dst am) :=
    ⟨s.ready,seg,s.clear,.memory site (by
      intro q p v mem
      rw [s.none] at mem
      exact (List.not_mem_nil mem).elim),s.ip,.refl _,s.guard,s.bus⟩
  have tr : HighCert.KernelTrace D (fun _ _ => False) w e sig i a c o := .issue wit
  have addr : (view a).ea am len = cqAddr h off := s.guard.eq
  have guard : (Direct.NicAdmin.load code len bits dst am).guard (view a) := by
    change Inside Direct.FlowCert.Dma ((view a).ea am len) (bits/8)
    rw [addr]
    exact ok.inside h
  have pub : Direct.HighCert.Public w (cqFetch h off code len bits dst am) := ok.publicRead h
  refine ⟨D,fun _ _ => False,⟨tr,wit.live (fun _ _ f => f.elim) (pub.atView site.stable)⟩,
    BootPair.ModelReplay.slotLoad s.ready.toReady s.clear s.ready.aperture load s.ip guard,
    SysTransition.readsMemory wit site (fun _ _ _ => ok.privateRead h _),?_,
    fun _ _ keep exc => (keep exc).elim⟩
  exact SysTransition.park_before (fun q v mem _ => by
    rw [s.stores] at mem
    contradiction) tr.replays

end Kernel.Proofs.Direct.SlotModel.NetRow
