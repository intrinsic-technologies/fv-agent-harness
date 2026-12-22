import Kernel.Proofs.RunGuardAdminPath
import Kernel.Proofs.AssemblySliceJoined

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open ProcessRun (fieldAddr field lm)
open SlotModel.Schedule (StartupBytes ChangeBytes)
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure PeerImage (m : Ram) (v : Fin 16) : Prop where
  root : memLoad m (fieldAddr v 728) 64 = c6iMetalLayout.slotPml4 v
  fsLow : (memLoad m (fieldAddr v 736) 64).toNat < 2^47
  fx : FxState.ValidSlot m v

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {x y b start : PlatformState} {k j l n : Nat} {i v : Fin 16} {ip entry sp : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerImage.loaded {m : Ram} (ctx : RoleLoader.Context m v entry sp) :
    PeerImage m v := by
  refine ⟨ctx.root,?_,FxState.valid_loaded ctx.fx⟩
  change (memLoad m (RoleLoader.proc v + 0x2e0) 64).toNat < 2^47
  rw [ctx.fs]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerImage.frame {m t : Ram} (h : PeerImage m v)
    (fr : Frame (fun p => RoleLoader.SavedRegion v p ∨ FxState.Save.region v p) m t) :
    PeerImage t v := by
  have saved := fr.mono (Q := RoleLoader.SavedRegion v) fun _ hp => .inl hp
  refine ⟨?_,?_,h.fx.frame (fr.mono fun _ hp => .inr hp)⟩
  · change memLoad t (RoleLoader.proc v + 0x2d8) 64 = _
    rw [← RoleLoader.cell_root,saved.load (RoleLoader.cell_inside v (j := 27) (by decide)),
      RoleLoader.cell_root]
    exact h.root
  · change (memLoad t (RoleLoader.proc v + 0x2e0) 64).toNat < 2^47
    rw [← RoleLoader.cell_fs,saved.load (RoleLoader.cell_inside v (j := 28) (by decide)),
      RoleLoader.cell_fs]
    exact h.fsLow

theorem InstalledAt.image (src : InstalledAt w e sig b k) (hb : Booted pin w e b)
    (role : RoleLoader.Role) : PeerImage (traceWith e sig b k).cpu.external role.slot := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := src
  obtain ⟨_,_,_,_,_,_,input,_,_,_,_,ret,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,_,first,trace⟩ := launch.via
  have init := input.initial.stable hb.1 ret.frame
  have ctx := (init.context role).frame (first.frame.mono fun _ hp => StartupBytes.context hp)
  apply (PeerImage.loaded ctx).frame
  apply trace.frame.mono
  intro p hp
  unfold RoleLoader.SavedRegion FxState.Save.region Kernel.Proofs.Direct.Window at hp
  rw [RoleLoader.proc_nat] at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
  change (¬ Kernel.Proofs.Direct.Window 0x123ff50 176 p) ∧ ¬ Kernel.Proofs.Direct.Window 0x20d4dc 4 p
  unfold Kernel.Proofs.Direct.Window
  by_cases zero : role.slot.val = 0 <;> omega

theorem firstImage (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (live : Transport.live lm (traceWith e sig b k) v) :
    PeerImage (traceWith e sig b k).cpu.external v := by
  have src := installedAtFirst hb (adminPath hb sig) first
  have state := src.2.1.2.first.topology.2.2.1 v
  have small : v.val < 3 := by
    apply Classical.byContradiction
    intro large
    rw [ite_eq_right large] at state
    change field (traceWith e sig b k) v lm.procStateOff = 0 at state
    change field (traceWith e sig b k) v lm.procStateOff = 1 ∨
      field (traceWith e sig b k) v lm.procStateOff = 2 at live
    rw [state] at live
    exact absurd live (by decide)
  have cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact src.image hb .service
  · exact src.image hb .tools
  · exact src.image hb .core

theorem PeerImage.through (h : PeerImage x.cpu.external v) (u : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y) : PeerImage y.cpu.external v := by
  apply h.frame
  apply (UserRun.UserEdge.protect path u.cpu).2.1.mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold RoleLoader.SavedRegion FxState.Save.region Kernel.Proofs.Direct.Window at hp
  rw [RoleLoader.proc_nat] at hp
  omega

end Kernel.Proofs.Direct.Assembly.Slice
