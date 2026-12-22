import Kernel.Proofs.ProcRecoveryLoadMapped

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def pageCount (m : Ram) (j : Nat) := pagesLeft (firstPage m j) (Check.endVal m (phAt j))

def segmentCost (i : Fin 16) (m : Ram) (j : Nat) (a : Ram) :=
  15 + (charge i (pageCount m j) (firstPage m j) a + afterMapCost m j)

def nextTable (i : Fin 16) (m : Ram) (j : Nat) (a : Ram) :=
  if phType m (phAt j) = 1 then grow i (pageCount m j) (firstPage m j) a else a

def oneCost (i : Fin 16) (m : Ram) (j : Nat) (a : Ram) :=
  4 + ((if phType m (phAt j) = 1 then segmentCost i m j a else 0) + 6)

variable {i : Fin 16} {s src info : Addr} {x y z : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {j n : Nat} {m t a : Ram}

theorem loadSegment (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (sel : Selected i s info j y z)
    (hi : j < 16) (load : phType y.ram (phAt j) = 1)
    (v : PhdrValid y.ram (phAt j) (elfSrcSize y.ram src)) :
    HighCert.PublicTrack w D (journal i) (segmentCost i y.ram j a) z
      (fun u => Bottom i s info j u ∧
        Delta i s y.ram (grow i (pageCount y.ram j) (firstPage y.ram j) a) u.ram) := by
  unfold segmentCost pageCount
  refine (HighCert.PublicTrack.ofDirect (segment h sel hi load v)).bind ?_
  rintro t ⟨map,f,fr⟩
  have spill := p.spill h fr
  refine (mapSegment hw h map v spill.space spill.tables).bind fun _ post => ?_
  exact afterMap hw h p v post spill f

theorem selectedRow (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (sel : Selected i s info j y z)
    (rows : ValidatedPhdrs y.ram n (elfSrcSize y.ram src)) (hi : j < n) :
    HighCert.PublicTrack w D (journal i)
      (if phType y.ram (phAt j) = 1 then segmentCost i y.ram j a else 0) z
      (fun u => Bottom i s info j u ∧ Delta i s y.ram (nextTable i y.ram j a) u.ram) := by
  unfold nextTable
  by_cases load : phType y.ram (phAt j) = 1
  · rw [ite_eq_left load,ite_eq_left load]
    exact loadSegment hw h p sel (Nat.lt_of_lt_of_le hi rows.2.1) load ((rows.2.2 j hi).2.2 load)
  · rw [ite_eq_right load,ite_eq_right load]
    refine .done ⟨sel.skip load,?_⟩
    rw [sel.mem]
    exact ⟨p.space,Frame.refl _,p.tables,id,fun _ _ => id⟩

theorem Caller.infoFrame (h : Caller i s src info x) (f : Frame (outside i s) m t) :
    Frame (Window info.toNat 20) m t := by
  have := h.stack
  have := h.dest
  have := h.high
  refine f.mono ?_
  intro addr hp
  unfold Window at hp
  exact h.above (by omega) (by omega)

theorem Caller.readCount (h : Caller i s src info x) (f : Frame (outside i s) m t)
    (count : memLoad m (info+16) 32 = BitVec.ofNat 32 n) :
    memLoad t (info+16) 32 = BitVec.ofNat 32 n := by
  have loc : Inside (Window info.toNat 20) info 20 :=
    ⟨h.header.1,h.header.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ((h.infoFrame f).load (n := 32) (loc.sub 16 4 (by decide))).trans count

theorem one (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (head : Head i s info j y)
    (rows : ValidatedPhdrs y.ram n (elfSrcSize y.ram src)) (hi : j < n)
    (count : memLoad y.ram (info+16) 32 = BitVec.ofNat 32 n) :
    HighCert.PublicTrack w D (journal i) (oneCost i y.ram j a) y
      (fun u => successor i s info j n u ∧ Delta i s y.ram (nextTable i y.ram j a) u.ram) := by
  unfold oneCost
  refine (HighCert.PublicTrack.ofDirect (classify head (Nat.lt_of_lt_of_le hi rows.2.1))).bind
    fun _ sel => ?_
  refine (selectedRow hw h p sel rows hi).bind ?_
  rintro z ⟨bottom,change⟩
  have get := h.readCount change.outside count
  refine HighCert.PublicTrack.ofDirect ((advance h bottom get hi rows.2.1).weaken ?_)
  rintro u ⟨next,mem⟩
  exact ⟨next,mem.symm ▸ change⟩

theorem one_frame (fr : Frame scratch m t) (hi : j < 16) (i : Fin 16) (a : Ram) :
    oneCost i t j a = oneCost i m j a ∧ nextTable i t j a = nextTable i m j a := by
  obtain ⟨ty,_,va,file,len⟩ := row_frame fr j hi
  unfold oneCost nextTable segmentCost pageCount afterMapCost segmentCopyCost firstPage Check.endVal
  rw [ty,va,file,len]
  exact ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
