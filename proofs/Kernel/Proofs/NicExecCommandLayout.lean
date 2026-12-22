import Kernel.Proofs.FlowCertAdminPublish
import Kernel.Proofs.FlowCertQueueCommand

namespace Kernel.Proofs.Direct.NicExec.Admin
open Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena FlowCert
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {h : Nat} {d z : Ena.Device}

def txAt (h : Nat) : Option IoQueue :=
  if h < 6 then none else if h = 6 then some txCq else some txSq

def rxAt (h : Nat) : Option IoQueue :=
  if h < 8 then none else if h = 8 then some rxCq else some rxSq

structure LayoutAt (h : Nat) (d : Ena.Device) : Prop where
  ready : d.resetFinished = true
  live : d.resetting = false
  enabled : d.ctrl.disabled = false
  tx : d.tx = txAt h
  rx : d.rx = rxAt h
  groups : 4 ≤ h → d.ctrl.groups = 0x1f
  rss : h = 10 → d.ctrl.rss = true
  host : d.ctrl.hostSet = true
  openAQ : d.ctrl.wedged = false
  extra : d.ctrl.extraCqs = []
  fresh : h < 4 → d.ctrl.groups = 0xff
  configured : d.ctrl.aenqConfigured = decide (4 ≤ h)
  latch : 6 ≤ h → d.ctrl.txCqBase = enaTxCqBase ∧ d.ctrl.txDepth = 256
  intact : 6 ≤ h → d.ctrl.txSqDestroyed = false ∧ d.ctrl.txCqDestroyed = false

def effect (h : Nat) (d : Ena.Device) : Ena.Device :=
  match h with
  | 3 => {d with ctrl := {d.ctrl with aenqConfigured := true, groups := 0x1f, disabled := false}}
  | 4 => {d with ctrl := {d.ctrl with mtu := 1500}}
  | 5 => txCqReady d
  | 6 => txSqReady d
  | 7 => rxCqReady d
  | 8 => rxSqReady d
  | 9 => {d with ctrl := {d.ctrl with rss := true}}
  | _ => d

theorem LayoutAt.next (pre : LayoutAt h d) (lo : 2 ≤ h) (hi : h < 10) :
    LayoutAt (h+1) (effect h d) := by
  have heads : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
  rcases heads with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pre.ready,pre.live,pre.enabled,pre.tx,pre.rx,
      by intro; omega,by intro; omega,pre.host,pre.openAQ,pre.extra,
      fun _ => pre.fresh (by decide),pre.configured,
      by intro; omega,by intro; omega⟩
  · exact ⟨pre.ready,pre.live,rfl,pre.tx,pre.rx,
      fun _ => rfl,by intro; omega,pre.host,pre.openAQ,pre.extra,
      by intro; omega,rfl,
      by intro; omega,by intro; omega⟩
  · exact ⟨pre.ready,pre.live,pre.enabled,pre.tx,pre.rx,
      fun _ => pre.groups (by decide),by intro; omega,pre.host,pre.openAQ,pre.extra,
      by intro; omega,pre.configured,
      by intro; omega,by intro; omega⟩
  · exact ⟨pre.ready,pre.live,pre.enabled,rfl,pre.rx,
      fun _ => pre.groups (by decide),by intro; omega,pre.host,pre.openAQ,pre.extra,
      by intro; omega,pre.configured,
      fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  · exact ⟨pre.ready,pre.live,pre.enabled,rfl,pre.rx,
      fun _ => pre.groups (by decide),by intro; omega,pre.host,pre.openAQ,pre.extra,
      by intro; omega,pre.configured,
      fun _ => pre.latch (by decide),fun _ => ⟨rfl,(pre.intact (by decide)).2⟩⟩
  · exact ⟨pre.ready,pre.live,pre.enabled,pre.tx,rfl,
      fun _ => pre.groups (by decide),by intro; omega,pre.host,pre.openAQ,pre.extra,
      by intro; omega,pre.configured,
      fun _ => pre.latch (by decide),fun _ => pre.intact (by decide)⟩
  · exact ⟨pre.ready,pre.live,pre.enabled,pre.tx,rfl,
      fun _ => pre.groups (by decide),by intro; omega,pre.host,pre.openAQ,pre.extra,
      by intro; omega,pre.configured,
      fun _ => pre.latch (by decide),fun _ => pre.intact (by decide)⟩
  · exact ⟨pre.ready,pre.live,pre.enabled,pre.tx,pre.rx,
      fun _ => pre.groups (by decide),fun _ => rfl,pre.host,pre.openAQ,pre.extra,
      by intro; omega,pre.configured,
      fun _ => pre.latch (by decide),fun _ => pre.intact (by decide)⟩

theorem LayoutAt.published (pre : LayoutAt h d) (i : Ena.Input) (next : Nat) :
    LayoutAt h (completedDevice d i next) := by
  dsimp only [completedDevice]
  split <;> exact ⟨pre.ready,pre.live,pre.enabled,pre.tx,pre.rx,pre.groups,pre.rss,
    pre.host,pre.openAQ,pre.extra,pre.fresh,pre.configured,pre.latch,pre.intact⟩

theorem LayoutAt.staged (pre : LayoutAt h d) (lo : 2 ≤ h) (hi : h < 10) (i : Ena.Input)
    (done : z = completedDevice (if i.adminError != 0 then d else effect h d) i (h+1)) :
    LayoutAt h z ∨ LayoutAt (h+1) z := by
  subst z
  split
  · exact .inl (pre.published i _)
  · exact .inr ((pre.next lo hi).published i _)

end Kernel.Proofs.Direct.NicExec.Admin
