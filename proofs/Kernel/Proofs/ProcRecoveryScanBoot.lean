import Kernel.Proofs.ProcRecoveryScanLoop

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Complete (s src info entry : Addr) (n : BitVec 16) (a : Acc) (x : View) : Prop where
  exit : End s info false x
  fixed : Fixed s src entry n x.ram
  values : Values s a x.ram
  magic : EhdrMagicValid x.ram
  table : ValidatedPhdrs x.ram n.toNat (elfSrcSize x.ram src)
  bounds : a.Bounds entry n.toNat
  hit : a.found = true

def scanCost (b : ByteArray) := 19 + spent (types b) (elfPhCount b)

variable {s ret src info entry : Addr} {n : BitVec 16} {m : Ram} {kind : Nat → Nat}
  {j : Nat} {x y z : View} {w : InitialWorld} {r : RoleLoader.Role}

theorem seed (h : Validate.Caller s ret src info x) (r : Rows src entry n m kind j)
    (head : Head s src info n 0 z) (mem : z.ram = startMem s src entry n m) :
    Prefix s src info entry n m j 0 z := by
  have nz := r.table.1
  have ne : 0 ≠ n.toNat := by omega
  refine ⟨by rw [ite_eq_right ne]; exact head,?_,⟨Acc.empty,?_,Acc.empty_bounds _,?_⟩,?_⟩
  · rw [mem]; exact start_fixed h.localArea
  · rw [mem]; exact start_values h.localArea
  · intro lt; omega
  · rw [mem]; exact start_frame h.localArea

theorem Prefix.complete (p : Prefix s src info entry n m j n.toNat z)
    (h : Validate.Caller s ret src info x) (r : Rows src entry n m kind j) (magic : EhdrMagicValid m) :
    ∃ a, Complete s src info entry n a z := by
  have exit := p.position
  rw [ite_eq_left rfl] at exit
  obtain ⟨a,v,b,hit⟩ := p.acc
  exact ⟨a,exit,p.fixed,v,header_frame (scratch_frame h.low p.frame) magic,
    (r.current (x := z) h p.frame).table,b,hit r.index⟩

theorem boot (h : Validate.Caller s ret src info x) (d : Source.Module w r src x.ram)
    (a : Validate.Ready s src info x y) (hdr : HeaderBytes y.ram (r.bytes w))
    (tbl : TableBytes y.ram (r.bytes w)) :
    Cert (scanCost (r.bytes w)) y (fun z => Frame (outside s) y.ram z.ram ∧
      ∃ acc, Complete s src info y.regs[0] (Count.value y.ram) acc z) := by
  obtain ⟨valid,j,hj,load,lo,hi⟩ := Validate.stagedTable h d a hdr tbl
  have count : (Count.value y.ram).toNat = elfPhCount (r.bytes w) := hdr.count
  have rows : Rows src y.regs[0] (Count.value y.ram) y.ram (types (r.bytes w)) j :=
    ⟨valid,fun i k => (tbl.fields (i := i) (by rw [← count]; exact k)).1,hj,load,lo,hi⟩
  rw [scanCost,← count]
  refine (start h a).bind ?_
  rintro z ⟨head,mem⟩
  exact (iterate h rows (seed h rows head mem) _ (Nat.le_refl _)).weaken fun _ p =>
    ⟨p.frame,p.complete h rows a.magic⟩

end Kernel.Proofs.Direct.ProcRecovery.Scan
