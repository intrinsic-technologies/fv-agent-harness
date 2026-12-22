import Harness.Proofs.ProcessResultsSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open Harness.Spec.Headline Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Spec.Platform Kernel.Spec.Elf
open X86.Machine (Ram)

inductive Records : Bytes → List ResultIO.Entry → Prop
  | nil : Records [] []
  | cons {ino name rest : Bytes} {dir : Bool} {tail : List ResultIO.Entry} :
      ino.length = 8 → name.length ≤ 60 → 0 ∉ name → Records rest tail →
      Records (ino ++ [72,0,if dir then 4 else 8] ++ name ++
        List.replicate (61-name.length) 0 ++ rest) (⟨name,dir⟩ :: tail)

theorem Records.size {raw names} (h : Records raw names) : raw.length = 72 * names.length := by
  induction h with
  | nil => rfl
  | cons len small _ _ ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    omega

abbrev Item := ProcessView.Files.Inode × Bytes

def decode (m : Ram) : Item → ResultIO.Entry :=
  fun (u,b) => ⟨b,decide (ProcessView.Files.mode m u &&& 0o170000 = 0o40000)⟩

def encode (m : Ram) : Item → Bytes :=
  fun (u,b) => ProcessView.Files.dirent m u b

theorem records {m : Ram} {u pos cap raw last}
    (h : ProcessView.Files.Entries m u pos cap raw last) :
    ∃ items : List Item,
      (∀ x ∈ items, ProcessView.Files.nameAt m x.1 x.2) ∧
      raw = items.flatMap (encode m) ∧ items.length ≤ cap ∧
      Records raw (items.map (decode m)) := by
  induction h with
  | full => exact ⟨[],by simp,rfl,Nat.le_refl _,.nil⟩
  | done => exact ⟨[],by simp,rfl,Nat.zero_le _,.nil⟩
  | @more pos cap v name tail last _ _ good _ ih =>
    obtain ⟨xs,valid,rfl,bound,recTail⟩ := ih
    refine ⟨(v,name) :: xs,?_,rfl,Nat.succ_le_succ bound,?_⟩
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | mem
      · exact good
      · exact valid x mem
    · let ino := (littleEndianBytes (ProcessView.Files.generation m v).toNat 8).data.toList
      have len : ino.length = 8 := by simp [ino,littleEndianBytes]
      have step := Records.cons (dir := decide (ProcessView.Files.mode m v &&& 0o170000 = 0o40000))
        len good.1 good.2.1 recTail
      rw [List.map_cons]
      change Records _ (⟨name,decide (ProcessView.Files.mode m v &&& 0o170000 = 0o40000)⟩ :: _)
      simpa only [ProcessView.Files.dirent,ino,decide_eq_true_eq] using step

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
