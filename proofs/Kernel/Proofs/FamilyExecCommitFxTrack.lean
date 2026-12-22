import Kernel.Proofs.FamilyExecCommitResetStores
import Kernel.Proofs.NicAdminMacCopyRxCheck
import Kernel.Proofs.SysTransitionReadsMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Direct.RoleLoader (proc proc_nat tf tf_nat ResetCall exec_stack Fx canonical_fx)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {i : Fin 16} {x y z : View} {w : InitialWorld} {entry sp p : Addr}

abbrev ExecFxArgs (i : Fin 16) :=
  SlotModel.HighCopy.Args 0x123fe40 0x20181a (proc i) 0x20c040 512

abbrev ExecFxResult (i : Fin 16) :=
  Direct.HighCopy.Post 0x123fe40 0x20181a (proc i) (proc i) 0x20c040 512

omit [Kernel.Proofs.NetworkConfig] in
theorem execFxArgs (call : ResetCall 0x123fe40 i entry sp x y) (mt : Matches y z) :
    ExecFxArgs i z := by
  have fetch : memLoad y.ram (0x123fe40+8) 64 = 0x20181a := by rw [call.mem,word64_at]; rfl
  refine ⟨mt.pc.trans call.pc,by rw [mt.regs,call.stack],by rw [mt.regs,call.dst],
    by rw [mt.regs,call.src],by rw [mt.regs,call.len],?_,by decide,
    (mt.mem.load (by direct_bounds)).trans fetch⟩
  refine ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨?_,?_⟩)⟩
  all_goals simp only [BitVec.reduceToNat] at lo hi; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execFxRom : Inside inRO 0x20c040 512 := by
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold inRO
  omega

theorem execFxCaller (args : ExecFxArgs i x) (code : Immutable x.ram) (pres : Present x.ram) :
    SlotModel.HighCopy.Caller 0x123fe40 0x20181a (proc i) (proc i) 0x20c040 0x20c040 512 x := by
  have base := proc_nat i
  have dest : Inside SlotModel.Workspace (proc i) 512 :=
    ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩
  refine ⟨args,fun _ => ⟨.inr ⟨rfl,execFxRom.mono fun _ h => .inr (.inl h)⟩,?_⟩,
    fun _ => ⟨.inr ⟨rfl,dest.mono fun _ => .inl⟩,?_⟩,fun _ => by decide,?_,?_⟩
  · intro k hk
    rw [bump,code _ (.inr (execFxRom.byte k hk))]
    rfl
  · exact fun k hk => pres _ (SlotModel.Workspace.input (dest.byte k hk))
  all_goals
    intro _
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega

theorem execFxTrack (args : ExecFxArgs i x) (hw : valid w) (code : Immutable x.ram)
    (pres : Present x.ram) :
    HighCert.ATrackX w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (Direct.HighCopy.cost 512) x (ExecFxResult i x) := by
  have call := execFxCaller args code pres
  have base := proc_nat i
  have dest : Inside SlotModel.Workspace (proc i) 512 :=
    ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩
  have pos (k : Nat) (hk : k < 512) : (proc i + bump k).toNat = (proc i).toNat + k :=
    addr_sum _ k (by omega)
  have source (k : Nat) (hk : k < 512) : (0x20c040 + bump k).toNat < 0x20c578 :=
    (execFxRom.byte k hk).2
  refine HighCert.ATrackX.journal_outside
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.HighCopy.memcpy_tameP call
      ?_ (Direct.HighCopy.input_stable (dest.mono fun _ h => SlotModel.Workspace.input h))
      (fun k hk _ _ => .inl (dest.byte k hk)) ?_ ?_ ?_ ?_
      (Direct.HighCert.OffKey.low hw (by decide)) (Direct.HighCert.OffKey.low hw (by omega))
      (by decide) (by decide))
  · intro k hk dma
    have := source k hk
    unfold Direct.HighCert.Dma at dma
    omega
  · intro _ k hk
    have := source k hk
    exact SysTransition.low_private (by omega)
  · intro _ k hk
    have := pos k hk
    exact SysTransition.low_private (by omega)
  · intro k hk
    have := pos k hk
    exact execContextFree (i := i) (by omega) (by omega)
  · exact fun _ hp stack => (Nat.not_le_of_gt (HighCert.physKeep_low hp)) stack.1

theorem execFxCopied (code : Immutable x.ram) (copy : ExecFxResult i x y) :
    Fx y.ram (proc i) := by
  have same {a b : Option UInt8} {v : UInt8} (h : a = some (b.getD 0))
      (g : b = some v) : a = some v := by rw [h,g]; rfl
  intro k hk
  exact same (copy.copied k hk) (canonical_fx code k hk)

omit [Kernel.Proofs.NetworkConfig] in
theorem execFxFrame (copy : ExecFxResult i x y) : Frame (ExecResetKeep i) x.ram y.ram := by
  apply copy.frame.mono
  intro p hp
  have stk := hp.stack
  refine ⟨fun hit => hp.outside (.inr (.inl hit)),?_⟩
  simp only [BitVec.reduceToNat]
  unfold Window at stk ⊢
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
