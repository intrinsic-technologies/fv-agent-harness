import Kernel.Proofs.AssemblyDriverCheckedAvoid

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {K : Addr → Prop} {x : View} {h : Nat}

theorem worde8c (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1000 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1000 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1000 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1000 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1000 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem worde94 (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1008 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1008 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1008 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1008 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1008 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem wordea3 (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1038 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1038 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1038 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1038 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1038 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem wordeaf (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1030 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1030 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1030 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1030 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1030 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem wordebb (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1028 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1028 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1028 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1028 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1028 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem wordec7 (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1020 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1020 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1020 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1020 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1020 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem worded3 (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1018 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1018 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1018 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1018 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1018 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem wordedf (hh : h < 13) :
    Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + ((0x1010 : BitVec 32)).signExtend 64) 8 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (0x1601000#64 + bump (n.val*64) + ((0x1010 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (n.val*64) + ((0x1010 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (0x1601000#64 + bump (h*64) + ((0x1010 : BitVec 32)).signExtend 64).toNat ∧
      (0x1601000#64 + bump (h*64) + ((0x1010 : BitVec 32)).signExtend 64).toNat + 8 ≤ 0x1a00000 :=
    key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
