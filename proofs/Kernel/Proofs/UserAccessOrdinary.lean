import Kernel.Proofs.UserAccessLinear
import Kernel.Proofs.PairBoot

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Ordinary (seg : Segment) : Prop where
  system : Is_System_Segment seg = .ok false
  task : Is_Task_Segment seg = .ok false

theorem Ordinary.null (seg : Segment) : Ordinary (nullDataSegment seg) :=
  ⟨nullDataSegment_system seg,
    (show Is_Task_Segment (nullDataSegment seg) = Is_Task_Segment (flatData true) from rfl).trans
      (by rfl)⟩

theorem Ordinary.loaded {seg : Segment} {d : Runtime.Bits 64}
    (hd : seg.descriptor = Runtime.InitializedBits.ofValue d)
    (valid : seg.descriptor_valid = some true) (ordinary : d.extractLsb' 44 1 = 1) :
    Ordinary seg := by
  have flag : (Segment_Descriptor.S.partial seg.descriptor : Except (Runtime.Error Empty) _) =
      .ok 1 := by
    rw [hd, ← ordinary]
    unfold Segment_Descriptor.S.partial
    rw [readSlice_ofValue]
    rfl
  constructor
  · unfold Is_System_Segment
    rw [flag,valid]
    rfl
  · have code : (Segment_Descriptor.Code.partial seg.descriptor : Except (Runtime.Error Empty) _) =
        .ok (d.extractLsb' 43 1) := by
      rw [hd]
      unfold Segment_Descriptor.Code.partial
      rw [readSlice_ofValue]
      rfl
    have conf : (Segment_Descriptor.Conforming.partial seg.descriptor :
        Except (Runtime.Error Empty) _) = .ok (d.extractLsb' 42 1) := by
      rw [hd]
      unfold Segment_Descriptor.Conforming.partial
      rw [readSlice_ofValue]
      rfl
    have bit : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
    unfold Is_Task_Segment Get_Segment_Type Is_Conforming_Code_Segment
      Is_Non_Conforming_Code_Segment Is_Data_Segment Is_Code_Segment
    rw [flag,code,conf]
    rcases bit (d.extractLsb' 43 1) with c | c <;>
      rcases bit (d.extractLsb' 42 1) with b | b <;> rw [c,b] <;> rfl

theorem Ordinary.flat {seg : Segment} (h : Ordinary seg)
    (code : seg.is_code.isSome) (stack : seg.is_stack.isSome)
    (data : seg.is_64bit_mode_data_segment = some false) (off : Addr) :
    SegmentOK seg off off :=
  ⟨⟨fun s _ cs lma => computeLinearAddress_of_unused_base s seg off cs lma data h.system,
    h.system, code, isNullSegmentSelector_ok _⟩,stack,h.task⟩

theorem Ordinary.based {seg : Segment} (h : Ordinary seg)
    (code : seg.is_code.isSome) (stack : seg.is_stack.isSome)
    (data : seg.is_64bit_mode_data_segment = some true) {base : Addr}
    (hb : Get_Segment_Base seg = .ok base) (off : Addr) :
    SegmentOK seg off (base + off) :=
  ⟨⟨fun s _ cs lma => computeLinearAddress_of_base s seg off base cs lma data false h.system hb,
    h.system, code, isNullSegmentSelector_ok _⟩,stack,h.task⟩

structure OrdinaryData {σ : Type} (s : X86.State σ) : Prop where
  ds : Ordinary s.DS
  es : Ordinary s.ES
  fs : Ordinary s.FS
  gs : Ordinary s.GS

theorem OrdinaryData.transfer {σ τ : Type} {s : X86.State σ} {t : X86.State τ}
    (h : OrdinaryData s) (ds : t.DS = s.DS) (es : t.ES = s.ES)
    (fs : t.FS = s.FS) (gs : t.GS = s.GS) : OrdinaryData t :=
  ⟨ds.symm ▸ h.ds, es.symm ▸ h.es, fs.symm ▸ h.fs, gs.symm ▸ h.gs⟩

end Kernel.Proofs.Direct.UserAccess
