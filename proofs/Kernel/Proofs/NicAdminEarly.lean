import Kernel.Proofs.NicAdminPublish
import Kernel.Proofs.NicBarEventSplit
import Kernel.Proofs.FlowCertFeature

namespace Kernel.Proofs.Direct.NicAdmin

open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}

structure Early (d : Ena.Device) : Prop where
  read : d.ctrl.readRequest = none
  tx : d.tx = none
  rx : d.rx = none
  tail : d.ctrl.txTail = none
  pending : d.ctrl.txPending = []
  pool : d.ctrl.rxPool = []
  credit : d.ctrl.credits = 0
  openAQ : d.ctrl.wedged = false
  extra : d.ctrl.extraCqs = []
  fresh : d.ctrl.groups = 0xff
  configured : d.ctrl.aenqConfigured = false
  empty : d.ctrl.pendingEvents = []
  host : 1 ≤ d.adminHead → d.ctrl.failed = false → d.ctrl.hostSet = true

theorem after_reset : Early {resetFinished := true} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun h _ => absurd h (by decide)⟩

def earlyWire : Nat → ByteArray
  | 0 => wire 0 FlowCert.hostBytes
  | 1 => wire 1 FlowCert.attributeBytesArray
  | _ => wire 2 FlowCert.getGroupsBytes

private theorem Early.hostSet (e : Early d) :
    Early {d with ctrl := {d.ctrl with hostSet := true}} :=
  ⟨e.read,e.tx,e.rx,e.tail,e.pending,e.pool,e.credit,e.openAQ,e.extra,e.fresh,e.configured,
    e.empty,fun _ _ => rfl⟩

private theorem words_nic (t : Kernel.Proofs.Checked.Ena.Step cfg m) (a : Nat) (ws : List Nat) :
    (putWords t a ws).nic = t.nic := by
  unfold putWords
  apply List.foldlRecOn (motive := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => u.nic = t.nic) _ _ rfl
  intro u ih j _
  exact (RunService.field_nic u _ _ _ _).trans ih

private theorem host_effect (t : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat) :
    adminCommand t (wire 0 FlowCert.hostBytes) out =
        (withCtrl t {t.nic.ctrl with hostSet := true}, 0) ∨
      adminCommand t (wire 0 FlowCert.hostBytes) out = (t, 5) := by
  cases valid : hostValid cfg t.ram 0x1608000
  · right
    obtain ⟨_,_,op,res,feature,tail⟩ := FlowCert.hostHeader
    simp only [adminCommand,op,res,feature,tail,FlowCert.hostAddress,valid]
    rfl
  · exact .inl (FlowCert.hostCommandBody t out valid)

private theorem attributes_effect (t : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat) :
    (adminCommand t (wire 1 FlowCert.attributeBytesArray) out).2 = 0 ∧
    (adminCommand t (wire 1 FlowCert.attributeBytesArray) out).1.nic = t.nic := by
  rw [FlowCert.attributesBody]
  exact ⟨rfl,by simp only [RunService.field_nic,RunService.bytes_nic]⟩

private theorem groups_effect (t : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat) :
    (adminCommand t (wire 2 FlowCert.getGroupsBytes) out).2 = 0 ∧
    (adminCommand t (wire 2 FlowCert.getGroupsBytes) out).1.nic = t.nic := by
  have eq : adminCommand t (wire 2 FlowCert.getGroupsBytes) out =
      (putWords t (out + 8) [0xff, t.nic.ctrl.groups], 0) := by
    obtain ⟨_,_,op,res,feature,tail,_,_⟩ := FlowCert.getGroupsFields
    simp only [adminCommand,op,res,feature,tail]
    rfl
  rw [eq]
  exact ⟨rfl,words_nic _ _ _⟩

private theorem command_early (e : Early t.nic) (h : t.nic.adminHead < 3) (out : Nat) :
    let v := adminCommand t (earlyWire t.nic.adminHead) out
    Early v.1.nic ∧ (v.2 = 0 → v.1.nic.ctrl.failed = false → v.1.nic.ctrl.hostSet = true) := by
  have cases : t.nic.adminHead = 0 ∨ t.nic.adminHead = 1 ∨ t.nic.adminHead = 2 := by omega
  rcases cases with eq | eq | eq
  · dsimp only
    rw [eq]
    rcases host_effect t out with run | run
    · rw [show earlyWire 0 = wire 0 FlowCert.hostBytes from rfl,run]
      exact ⟨e.hostSet,fun _ _ => rfl⟩
    · rw [show earlyWire 0 = wire 0 FlowCert.hostBytes from rfl,run]
      exact ⟨e,fun bad => by simp at bad⟩
  · dsimp only
    rw [eq,show earlyWire 1 = wire 1 FlowCert.attributeBytesArray from rfl]
    obtain ⟨_,same⟩ := attributes_effect t out
    rw [same]
    exact ⟨e,fun _ ok => e.host (by omega) ok⟩
  · dsimp only
    rw [eq,show earlyWire 2 = wire 2 FlowCert.getGroupsBytes from rfl]
    obtain ⟨_,same⟩ := groups_effect t out
    rw [same]
    exact ⟨e,fun _ ok => e.host (by omega) ok⟩

private theorem dispatch_early (i : Ena.Input) (u : Kernel.Proofs.Checked.Ena.Step cfg m) (e : Early u.nic)
    (v : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) (ve : Early v.1.nic)
    (vhost : v.2 = 0 → v.1.nic.ctrl.failed = false → v.1.nic.ctrl.hostSet = true) :
    let r := if i.adminError != 0 then (u,i.adminError.toNat) else v
    Early r.1.nic ∧ (r.2 = 0 → r.1.nic.ctrl.failed = false → r.1.nic.ctrl.hostSet = true) := by
  dsimp only
  split
  · rename_i bad
    refine ⟨e,fun code _ => ?_⟩
    have ne : i.adminError ≠ 0 := by simpa using bad
    exact (ne (UInt8.toNat_inj.mp code)).elim
  · exact ⟨ve,vhost⟩

private theorem publish_early (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (h id : Nat) (v : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) (e : Early v.1.nic)
    (host : v.2 = 0 → v.1.nic.ctrl.failed = false → v.1.nic.ctrl.hostSet = true) :
    let t := publish i h id v.2 v.1
    Early t.nic ∧ t.nic.adminHead = h+1 := by
  dsimp only
  have eq : (publish i h id v.2 v.1).nic =
      {(if rejected i v.2 then {v.1.nic with ctrl := {v.1.nic.ctrl with failed := true}}
        else v.1.nic) with adminHead := h+1} :=
    publish_nic dma i h id v.2 v.1
  have head : (publish i h id v.2 v.1).nic.adminHead = h+1 := by rw [eq]
  have ctrl : (publish i h id v.2 v.1).nic.ctrl = if rejected i v.2 then {v.1.nic.ctrl with failed := true}
      else v.1.nic.ctrl := by
    rw [eq]
    split <;> rfl
  have queues : (publish i h id v.2 v.1).nic.tx = v.1.nic.tx ∧ (publish i h id v.2 v.1).nic.rx = v.1.nic.rx := by
    rw [eq]
    split <;> exact ⟨rfl,rfl⟩
  have field {α : Type} (f : ControllerState → α)
      (hf : ∀ c : ControllerState, f {c with failed := true} = f c) :
      f (publish i h id v.2 v.1).nic.ctrl = f v.1.nic.ctrl := by
    rw [ctrl]
    split
    · exact hf _
    · rfl
  refine ⟨⟨(field (·.readRequest) fun _ => rfl).trans e.read,queues.1.trans e.tx,
    queues.2.trans e.rx,(field (·.txTail) fun _ => rfl).trans e.tail,
    (field (·.txPending) fun _ => rfl).trans e.pending,(field (·.rxPool) fun _ => rfl).trans e.pool,
    (field (·.credits) fun _ => rfl).trans e.credit,(field (·.wedged) fun _ => rfl).trans e.openAQ,
    (field (·.extraCqs) fun _ => rfl).trans e.extra,(field (·.groups) fun _ => rfl).trans e.fresh,
    (field (·.aenqConfigured) fun _ => rfl).trans e.configured,
    (field (·.pendingEvents) fun _ => rfl).trans e.empty,fun _ clean => ?_⟩,head⟩
  obtain ⟨code,_,_,_,_,failed⟩ := publish_clean dma i h id v.2 v.1 clean
  rw [field (·.hostSet) fun _ => rfl]
  exact host code failed

private theorem admin_one_early (dma : cfg.dma = c6iMetalLayout.nicDma)
    (e : Early s.nic) (h : s.nic.adminHead < 3) (i : Ena.Input)
    (bytes : AqBytes s.ram s.nic.adminHead (earlyWire s.nic.adminHead)) :
    ∃ t, adminOne i enaAqBase enaAcqBase 32 32 s = some t ∧
      Early t.nic ∧ t.nic.adminHead = s.nic.adminHead+1 := by
  let u := putField s (slot s.nic.adminHead + 4) 60 0
  have cleared : u.nic = s.nic := FlowCert.clearedSlot s dma _
  have ue : Early u.nic := cleared ▸ e
  have uh : u.nic.adminHead = s.nic.adminHead := by rw [cleared]
  obtain ⟨ve,vhost⟩ := command_early ue (uh ▸ h) (slot s.nic.adminHead)
  rw [uh] at ve vhost
  obtain ⟨re,rhost⟩ := dispatch_early i u ue _ ve vhost
  have cases : s.nic.adminHead = 0 ∨ s.nic.adminHead = 1 ∨ s.nic.adminHead = 2 := by omega
  have run : ∃ c, earlyWire s.nic.adminHead = wire s.nic.adminHead c := by
    rcases cases with eq | eq | eq <;> rw [eq] <;> exact ⟨_,rfl⟩
  obtain ⟨c,wc⟩ := run
  rw [wc] at bytes re rhost
  have step := FlowCert.wireStep s i rfl (by omega) e.openAQ bytes
  dsimp only at step
  exact ⟨_,step,publish_early dma i _ _ _ re rhost⟩

structure Progress (cfg : Ena.Config) (h : Nat) (failed : Bool)
    (d : Ena.Device) (r : Ram) : Prop where
  early : Early d
  head : d.adminHead = h ∨ d.adminHead = h+1
  stalled : d.adminHead = h → d.ctrl.failed = failed
  reply : h = 1 → d.adminHead = 2 → d.ctrl.failed = false → Reply cfg r

theorem Early.stay (e : Early d) (cfg : Ena.Config) (m : Ram) :
    Progress cfg d.adminHead d.ctrl.failed d m :=
  ⟨e,.inl rfl,fun _ => rfl,fun h h' => by omega⟩

theorem Early.notify (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg s.ram)
    (e : Early s.nic) (h : s.nic.adminHead < 3)
    (bytes : AqBytes s.ram s.nic.adminHead (earlyWire s.nic.adminHead)) (i : Ena.Input) :
    let t := adminNotify i s (s.nic.adminHead+1)
    Progress cfg s.nic.adminHead s.nic.ctrl.failed t.nic t.ram := by
  obtain ⟨t,run,post,adv⟩ := admin_one_early dma e h i bytes
  have eq : adminNotify i s (s.nic.adminHead+1) = t :=
    FlowCert.notifyOne dma regs rfl (by omega) run
  dsimp only
  rw [eq]
  refine ⟨post,.inr adv,fun same => by omega,?_⟩
  intro one _ clean
  have attr : AqBytes s.ram 1 (wire 1 FlowCert.attributeBytesArray) := by
    rw [one] at bytes
    exact bytes
  rw [one] at eq
  rw [← eq] at clean ⊢
  exact (admin_notify_reply dma i s regs one e.openAQ attr).2 clean

theorem Early.control (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg s.ram)
    (e : Early s.nic) (h : s.nic.adminHead < 3)
    (doorbell : s.nic.ctrl.adminTail = none ∨ s.nic.ctrl.adminTail = some (s.nic.adminHead+1))
    (bytes : AqBytes s.ram s.nic.adminHead (earlyWire s.nic.adminHead)) (i : Ena.Input) :
    let t := serviceControl s i
    Progress cfg s.nic.adminHead s.nic.ctrl.failed t.nic t.ram := by
  dsimp only
  rw [NicBar.control_split]
  have read : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,e.read]
  rw [read]
  have admin : Progress cfg s.nic.adminHead s.nic.ctrl.failed
      (NicBar.adminPhase s i).nic (NicBar.adminPhase s i).ram := by
    unfold NicBar.adminPhase
    rcases doorbell with none | tail
    · simp only [none]
      exact e.stay _ _
    · simp only [tail]
      split
      · let u := withCtrl s {s.nic.ctrl with adminTail := none}
        have ue : Early u.nic :=
          ⟨e.read,e.tx,e.rx,e.tail,e.pending,e.pool,e.credit,e.openAQ,e.extra,e.fresh,
            e.configured,e.empty,e.host⟩
        exact Early.notify (s := u) dma regs ue h bytes i
      · exact e.stay _ _
  have off : NicBar.offerEvent (NicBar.adminPhase s i) i = NicBar.adminPhase s i :=
    NicBar.offerEvent_disabled _ i (.inr admin.early.configured)
  have send : NicBar.sendEvent (NicBar.adminPhase s i) i = NicBar.adminPhase s i := by
    simp only [NicBar.sendEvent,admin.early.empty]
  simp only [NicBar.eventSuffix,off,send]
  exact admin

end Kernel.Proofs.Direct.NicAdmin
