import Kernel.Proofs.ProcessLaunchMap
import Kernel.Proofs.ProcRecoveryLoadRows
import Kernel.Proofs.ProcRecoveryStaged

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {i : Fin 16} {s src info : Addr} {x y z u : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {j n : Nat} {m t a b : Ram}

def RowValue (elf : ByteArray) (j : Nat) (va : Addr) : UInt8 :=
  let ph := parsePhdr elf j
  let off := va.toNat - ph.pVaddr
  if off < ph.pFilesz then baByte elf (ph.pOffset + off) else 0

def RowBytes (elf : ByteArray) (j : Nat) (i : Fin 16) (m t : Ram) : Prop :=
  ∀ va : Addr, 0x100000000 ≤ va.toNat → va.toNat < 0x102000000 →
    if (parsePhdr elf j).pVaddr ≤ va.toNat ∧
        va.toNat < (parsePhdr elf j).pVaddr + (parsePhdr elf j).pMemsz then
      peek t (physical i va) = some (RowValue elf j va)
    else Mapped m i va → peek t (physical i va) = peek m (physical i va)

def CopyBody (w : InitialWorld) (D : Addr → Prop) (r : RoleLoader.Role)
    (i : Fin 16) (s src : Addr) (j : Nat) (m : Ram) : Prop :=
  ∀ y : View, CopyHead i s 0 y → Prepared w r i s src j m y.ram →
    HighCert.PublicTrack w D (journal i) (segmentCopyCost m j) y (fun z =>
      CopyExit i s (phMemsz m (phAt j)) y z ∧
      ∀ va : Addr, 0x100000000 ≤ va.toNat → va.toNat < 0x102000000 →
        peek z.ram (physical i va) =
          if (phVa m (phAt j)).toNat ≤ va.toNat ∧
              va.toNat < (phVa m (phAt j)).toNat + (phMemsz m (phAt j)).toNat then
            some (if va.toNat - (phVa m (phAt j)).toNat < (phFilesz m (phAt j)).toNat
              then baByte (r.bytes w) ((phOff m (phAt j)).toNat +
                (va.toNat - (phVa m (phAt j)).toNat)) else 0)
          else peek y.ram (physical i va))

theorem finishRow (h : Caller i s src info x) (p : RowInput w r i s src info a m)
    (delta : Delta i s m b y.ram) (ready : Prepared w r i s src j m y.ram)
    (post : CopyExit i s (phMemsz m (phAt j)) y z) :
    Cert 12 z (fun u => Bottom i s info j u ∧ Delta i s m b u.ram ∧
      Frame (fun p => ¬ statusWords s p) z.ram u.ram) := by
  have through := delta.trans (post.change.delta h ready.space delta.tables)
  have ptr := (p.after h through).dest
  have idx := (ready.after h post.change).fields.index
  refine (status h post.toBase post.pc ptr idx).weaken ?_
  rintro t ⟨next,fr⟩
  exact ⟨next,through.trans (localDelta h through.space through.tables
    (fr.mono fun _ no hit => no (.inr hit))),fr⟩

theorem loadRow (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (sel : Selected i s info j y z)
    (hi : j < 16) (load : phType y.ram (phAt j) = 1)
    (v : PhdrValid y.ram (phAt j) (elfSrcSize y.ram src))
    (tab : TableBytes y.ram (r.bytes w)) (hj : j < elfPhCount (r.bytes w))
    (body : CopyBody w D r i s src j y.ram) :
    HighCert.PublicTrack w D (journal i) (segmentCost i y.ram j a) z
      (fun u => Bottom i s info j u ∧
        Delta i s y.ram (grow i (pageCount y.ram j) (firstPage y.ram j) a) u.ram ∧
        RowBytes (r.bytes w) j i y.ram u.ram) := by
  unfold segmentCost pageCount afterMapCost
  refine (HighCert.PublicTrack.ofDirect (segment h sel hi load v)).bind ?_
  rintro t ⟨map,f,fr⟩
  have spill := p.spill h fr
  refine (mapLoopKeep hw h map (firstValid v) spill.space spill.tables _ rfl).bind ?_
  rintro u ⟨post,old⟩
  refine (HighCert.PublicTrack.ofDirect (copyStart h post.toBase post.pc)).bind ?_
  rintro q ⟨head,mem⟩
  have st := post.prepare h p v spill f
  rw [← mem] at st
  refine (body q head st.2).bind ?_
  rintro l ⟨done,written⟩
  refine .ofDirect ((finishRow h p st.1 st.2 done).weaken ?_)
  rintro e ⟨next,change,status⟩
  refine ⟨next,change,?_⟩
  intro va lo upper
  have sm : Small va := ⟨lo,by omega⟩
  have high := physical_high i sm
  have bound : s.toNat + 16 ≤ 0x123fff8 := by
    have := h.stack
    have := h.dest
    have := h.high
    omega
  have final := status (physical i va) (by unfold statusWords Window; omega)
  have value := written va lo upper
  obtain ⟨_,off,base,file,len⟩ := tab.fields hj
  rw [off,base,file,len] at value
  rw [final,value]
  split
  · rfl
  · intro prior
    have pre := old va sm (spill.prior va sm prior)
    rw [mem,errorFrame h u.ram (physical i va) (by unfold Window; omega),pre]
    exact fr _ (by unfold spills Window; omega)

end Kernel.Proofs.Direct.ProcRecovery.Load
