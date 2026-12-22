import Kernel.Proofs.DmaRunBurst
import Kernel.Spec.Guarantees.Dma

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s v : Kernel.Proofs.Checked.Ena.Step cfg m} {out h : Nat}

def cleared (out : Nat) := (List.range 60).map (out + 4 + ·)

def header (out : Nat) (ext : Bool) :=
  ([0,1,2] ++ (if ext then [4,5] else []) ++ [6,7,3]).map (out + ·)

def acqFields (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out _h id code owner : Nat) (ext : UInt16) :=
  let t := putField (putField s out 2 id) (out + 2) 1 code
  let t := if ext.toNat == 0 then t else putField t (out + 4) 2 ext.toNat
  putField (putField t (out + 6) 2 0) (out + 3) 1 owner

private theorem fields (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (lo : 0x1602000 ≤ out) (hi : out + 64 ≤ 0x1602800)
    (h id code owner : Nat) (ext : UInt16) :
    Stored s (acqFields s out h id code owner ext) .other (header out (ext != 0)) := by
  let a := putField s out 2 id
  let b := putField a (out+2) 1 code
  let c := if ext.toNat == 0 then b else putField b (out+4) 2 ext.toNat
  let d := putField c (out+6) 2 0
  have fa := stored_field s (a := out) (n := 2) id .other
    (fun j hj => target dma (by omega))
  have fb := stored_field a (a := out+2) (n := 1) code .other
    (fun j hj => target dma (by omega))
  have fc : Stored b c .other (if ext != 0 then [out+4,out+5] else []) := by
    unfold c
    by_cases zero : ext.toNat = 0
    · have eq : ext = 0 := UInt16.toNat_inj.mp zero
      rw [eq]
      exact ⟨.refl _ _,rfl,rfl⟩
    · have ne : ext ≠ 0 := fun eq => zero (eq ▸ rfl)
      rw [ite_eq_right (fun e => zero (beq_iff_eq.mp e)),ite_eq_left (bne_iff_ne.mpr ne)]
      exact stored_field b (a := out+4) (n := 2) ext.toNat .other
        (fun j hj => target dma (by omega))
  have fd := stored_field c (a := out+6) (n := 2) 0 .other
    (fun j hj => target dma (by omega))
  have fe := stored_field d (a := out+3) (n := 1) owner .other
    (fun j hj => target dma (by omega))
  have data := (((fa.trans fb).trans fc).trans fd).trans fe
  cases e : (ext != 0) <;> rw [e] at data <;> exact data

def acqReply (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out h id code owner : Nat) (ext : UInt16) :=
  let t := acqFields s out h id code owner ext
  {t with nic := {t.nic with adminHead := h+1}}

private theorem ordered (lt : h < 32) (ext : Bool) :
    let out := enaAcqBase + 64 * h
    cleared out ++ header out ext = Dma.adminAddresses h ext := by
  dsimp only [cleared,header,Dma.adminAddresses]
  simp only [Nat.mod_eq_of_lt lt,List.map_append,List.map_map]
  have eq : (fun i => enaAcqBase + 64*h + (i + 4)) =
      (fun i => enaAcqBase + 64*h + 4 + i) := by funext i; omega
  simp only [Function.comp_def,eq,List.append_assoc]

theorem acq_reply (dma : cfg.dma = c6iMetalLayout.nicDma) (lt : h < 32)
    (id code owner : Nat) (ext : UInt16)
    (start : Burst s v .other (cleared (enaAcqBase + 64*h))) :
    let t := acqReply v (enaAcqBase + 64*h) h id code owner ext
    Burst s t .other (Dma.adminAddresses h (ext != 0)) ∧
    t.nic = {v.nic with adminHead := h+1} ∧ t.txFrames = v.txFrames := by
  let out := enaAcqBase + 64*h
  let a := acqFields v out h id code owner ext
  let b := {a with nic := {a.nic with adminHead := h+1}}
  have lo : 0x1602000 ≤ out := Nat.le_add_right _ _
  have hi : out + 64 ≤ 0x1602800 := by
    change 0x1602000 + 64*h + 64 ≤ 0x1602800
    omega
  have fields' := fields v dma lo hi h id code owner ext
  have before : Burst s b .other (cleared out ++ header out (ext != 0)) := start.trans fields'.log
  rw [ordered lt] at before
  exact ⟨before,congrArg (fun d => {d with adminHead := h+1}) fields'.nic,fields'.tx⟩

end Kernel.Proofs.Direct.DmaRun
