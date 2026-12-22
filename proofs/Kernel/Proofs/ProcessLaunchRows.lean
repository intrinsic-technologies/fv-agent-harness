import Kernel.Proofs.ProcessLaunchPrefix
import Kernel.Proofs.ProcessLaunchImage

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
open Kernel.Spec.Guarantees ProcessLaunch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {i : Fin 16} {s src info : Addr} {x y z : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {j k : Nat} {a : Ram}

theorem oneBytes (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (head : Head i s info j y)
    (rows : ValidatedPhdrs y.ram (elfPhCount (r.bytes w)) (elfSrcSize y.ram src))
    (headers : Headers y.ram info (r.bytes w)) (hi : j < elfPhCount (r.bytes w))
    (count : memLoad y.ram (info+16) 32 = BitVec.ofNat 32 (elfPhCount (r.bytes w)))
    (tree : UserState.Tree a i) (bytes : PrefixBytes (r.bytes w) i y.ram j)
    (body : CopyBody w D r i s src j y.ram) :
    HighCert.PublicTrack w D (journal i) (oneCost i y.ram j a) y
      (fun u => successor i s info j (elfPhCount (r.bytes w)) u ∧
        Delta i s y.ram (nextTable i y.ram j a) u.ram ∧
        PrefixBytes (r.bytes w) i u.ram (j+1)) := by
  unfold oneCost
  refine (HighCert.PublicTrack.ofDirect (classify head (Nat.lt_of_lt_of_le hi rows.2.1))).bind
    fun _ sel => ?_
  refine (selectBytes hw h p sel rows headers hi tree bytes body).bind ?_
  rintro z ⟨bottom,change,after⟩
  have get := h.readCount change.outside count
  refine HighCert.PublicTrack.ofDirect ((advance h bottom get hi rows.2.1).weaken ?_)
  rintro u ⟨next,mem⟩
  refine ⟨next,?_⟩
  rw [mem]
  exact ⟨change,after⟩

theorem rowsBytes (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (head : Head i s info j y)
    (headers : Headers x.ram info (r.bytes w))
    (rows : ValidatedPhdrs x.ram (elfPhCount (r.bytes w)) (elfSrcSize x.ram src))
    (count : memLoad x.ram (info+16) 32 = BitVec.ofNat 32 (elfPhCount (r.bytes w)))
    (fr : Frame (outside i s) x.ram y.ram) (hi : j < elfPhCount (r.bytes w))
    (tree : UserState.Tree a i) (bytes : PrefixBytes (r.bytes w) i y.ram j)
    (copy : ∀ l m, CopyBody w D r i s src l m)
    (k : Nat) (eq : j+k = elfPhCount (r.bytes w)) :
    HighCert.PublicTrack w D (journal i) (rowsCost i x.ram k j a) y
      (fun u => RowsExit i s y.ram (finalTable i x.ram k j a) u ∧
        PrefixBytes (r.bytes w) i u.ram (elfPhCount (r.bytes w))) := by
  induction k generalizing j a y with
  | zero => omega
  | succ k ih =>
    rw [rowsCost,finalTable]
    have line := one_frame (h.scratch fr) (Nat.lt_of_lt_of_le hi rows.2.1) i a
    have hdr := headers.keep (h.scratch fr) (h.infoFrame fr) h.header
    have run := oneBytes hw h p head (h.rows fr rows) hdr hi (h.readCount fr count)
      tree bytes (copy j y.ram)
    rw [line.1,line.2] at run
    refine run.bind ?_
    rintro z ⟨next,delta,after⟩
    unfold successor at next
    split at next
    · rename_i more
      have nextTree := (nextCovers tree rows hi).1.tree
      refine (ih (p.after h delta) next (fr.trans delta.outside) more nextTree after
        (by omega)).weaken ?_
      exact fun _ pair => ⟨⟨pair.1.pc,pair.1.sp,delta.trans pair.1.delta⟩,pair.2⟩
    · have last : k = 0 := by omega
      rw [last,rowsCost,finalTable]
      have endRow : j+1 = elfPhCount (r.bytes w) := by omega
      rw [endRow] at after
      exact .done ⟨⟨next.1,next.2,delta⟩,after⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
