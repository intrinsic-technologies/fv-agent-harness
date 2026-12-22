import Kernel.Proofs.UserFaultDebug
import Kernel.Proofs.LeafOne

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000
set_option pp.structureInstances false

variable {σ : Type} {p : Processor} {s : X86.State σ}

theorem leaf14 {a b c d e f g h i j k l : BitVec 32}
    (max : (@Get_CPUID_Value σ p.cpuidBinding 0 0).run s = (.ok (a,b,c,d),s))
    (pt : (@Get_CPUID_Value σ p.cpuidBinding 7 0).run s = (.ok (e,f,g,h),s))
    (sub : (@Get_CPUID_Value σ p.cpuidBinding 0x14 0).run s = (.ok (i,j,k,l),s)) :
    (@CPUID_Leaf_Available σ p.cpuidBinding 0x14 0).run s =
      (.ok (if decide (Runtime.Unsigned (0x14 : Runtime.Bits 32) > Runtime.Unsigned a) then false
            else if Runtime.BitSlice.get f 25 1 == 0 then false
            else decide (Runtime.Unsigned (0 : Runtime.Bits 32) ≤ Runtime.Unsigned i)),s) := by
  unfold CPUID_Leaf_Available
  spec_bind_with max
  dsimp only
  split
  · rfl
  · spec_bind_with pt
    dsimp only
    split
    · rfl
    · spec_bind_with sub
      rfl

theorem pttt_query {a b c d : BitVec 32} {present reported : Bool}
    (hl : (@CPUID_Leaf_Available σ p.cpuidBinding 0x14 0).run s = (.ok present,s))
    (hr : (@Get_CPUID_Value σ p.cpuidBinding 0x14 0).run s = (.ok (a,b,c,d),s))
    (bit : Decode_CPUID_Feature CPUID_PTTT_Encoding a b c d = .ok reported) :
    (@CPUID_PTTT σ p.cpuidBinding).run s = (.ok (present && reported),s) := by
  have source : (@Read_CPUID_Feature σ p.cpuidBinding CPUID_PTTT_Encoding).run s =
      (.ok (present && reported),s) := by
    unfold Read_CPUID_Feature
    spec_bind_with hl
    cases present
    · rfl
    · spec_bind_with hr
      dsimp only
      rw [bit]
      rfl
  unfold CPUID_PTTT
  exact specM_liftNoSourceException_run (exception := X86.Exception) _ _ _ _ source

theorem pttt_disabled [inst : Bindings] (env : Walk.PlatformControls inst) (s : BusCpu) :
    CPUID_PTTT.run s = (.ok false,s) := by
  obtain ⟨e,he,hp,_⟩ := env
  let r : X86.State Ram := {s with external := s.external.ram}
  obtain ⟨⟨a,b,c,d⟩,hm⟩ := env_answers he r 0 0
  obtain ⟨⟨u,v,w,x⟩,ht⟩ := env_answers he r 7 0
  obtain ⟨⟨i,j,k,l⟩,hs⟩ := env_answers he r 0x14 0
  obtain ⟨bit,hb⟩ := decodeCPUIDFeature_run CPUID_PTTT_Encoding i j k l
  have known := he.1.2.2.2.2.1.2.2.2.2.2.2.2 r
  have ram := pttt_query (leaf14 hm ht hs) hs hb
  have off := Except.ok.inj ((congrArg Prod.fst ram).symm.trans known)
  have mx := cpuid_copy (s := r) (t := s) rfl rfl hm
  have tv := cpuid_copy (s := r) (t := s) rfl rfl ht
  have sb := cpuid_copy (s := r) (t := s) rfl rfl hs
  have bus := pttt_query (leaf14 mx tv sb) sb hb
  rw [off] at bus
  change (@CPUID_PTTT Uart.Bus inst.processor.cpuidBinding).run s = _
  rw [hp]
  exact bus

end Kernel.Proofs.Direct.UserFault
