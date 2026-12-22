import Kernel.Proofs.FsSyscallPipe2Posts

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (openFile pipeHeader OpenFile procAddr slotAddr)
open Kernel.Proofs.Direct.FsRun (TableBytes)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (pipeField)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

theorem refs_load (m : Ram) (j : Fin 128) :
    (openFile m j).refs = (memLoad m (openFileAddr lm j.val) 32).toNat :=
  congrArg Kernel.Proofs.KernelObjects.FdPipe.OpenFile.refs (Direct.FsRun.file_read m j)

section
variable {s M m0 r0 r : Ram} {i q : Fin 16} {f0 f1 : Fin 32} {j1 j2 : Fin 128}
  {A0 A1 : BitVec 16} {F0 F1 : BitVec 8} {V0 V1 : BitVec 32}

theorem final_open (pre : Frame TableBytes s m0)
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame TableBytes r0 r) (ne : j1 ≠ j2) (k : Fin 128) :
    openFile r k = if k = j1 then ⟨1,3,q.val⟩ else if k = j2 then ⟨1,4,q.val⟩ else openFile s k := by
  have base : openFile r k = openFile (allocRam m0 q.val j1.val j2.val) k := by
    rw [TableBytes.ofile post k,eq,stack_open _ _ _ (by decide) (by decide),
      stack_open _ _ _ (by decide) (by decide)]
    exact open_of_frame (installed_shared A0 A1 F0 F1 f0.isLt f1.isLt) shared_file k
  rw [base]
  by_cases e1 : k = j1
  · rw [ite_eq_left e1,e1]
    exact alloc_first q.isLt j1.isLt j2.isLt fun h => ne (Fin.ext h).symm
  · rw [ite_eq_right e1]
    by_cases e2 : k = j2
    · rw [ite_eq_left e2,e2]
      exact alloc_second q.isLt j2.isLt
    · rw [ite_eq_right e2,alloc_other q.isLt j1.isLt j2.isLt k (fun h => e1 (Fin.ext h))
        (fun h => e2 (Fin.ext h))]
      exact TableBytes.ofile pre k

theorem final_header
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame TableBytes r0 r) (p : Fin 16) :
    pipeHeader r p = pipeHeader (allocRam m0 q.val j1.val j2.val) p := by
  rw [TableBytes.header post p,eq,stack_header _ _ _ (by decide) (by decide),
    stack_header _ _ _ (by decide) (by decide)]
  exact header_of_frame (installed_shared A0 A1 F0 F1 f0.isLt f1.isLt) shared_pipe p

theorem final_cell (pre : Frame TableBytes s m0)
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame TableBytes r0 r) (fne : f0 ≠ f1) (k : Fin 16) (d : Fin 32) :
    memLoad r (fdAddr lm k d) 16 =
      if k = i ∧ d.val = f0.val then A0 else if k = i ∧ d.val = f1.val then A1
      else memLoad s (fdAddr lm k d) 16 := by
  have c := fd_nat' k d
  have hk := k.isLt
  have hd := d.isLt
  have st0 : (0x123fed8 : Addr).toNat = 0x123fed8 := rfl
  have st1 : (0x123fedc : Addr).toNat = 0x123fedc := rfl
  rw [post.load (n := 16) (table_fd k d),eq,read_past _ _ _ _ _ (by unfold Separate; omega),
    read_past _ _ _ _ _ (by unfold Separate; omega),
    installed_cell A0 A1 F0 F1 f0.isLt f1.isLt (fun h => fne (Fin.ext h)) k d,
    (alloc_below q.isLt j1.isLt j2.isLt).load (n := 16) (below_fd k d),pre.load (n := 16) (table_fd k d)]

theorem word16 {A : BitVec 16} {n : Nat} (h : A.toNat = n) (small : n < 2^16) :
    A = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  rw [h,BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt small).symm

theorem final_installed (pre : Frame TableBytes s m0)
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame TableBytes r0 r) (a0 : A0.toNat = j1.val+1) (a1 : A1.toNat = j2.val+1)
    (ne : j1 ≠ j2) (fne : f0 ≠ f1) : Installed s r i f0 f1 j1 j2 := by
  have h1 := j1.isLt
  have h2 := j2.isLt
  have fv : f1.val ≠ f0.val := fun h => fne (Fin.ext h).symm
  have rows := final_open (q := q) pre eq post ne
  have one (k : Fin 128) (v : OpenFile) (hv : openFile r k = v) (h : v.refs = 1) :
      memLoad r (openFileAddr lm k.val) 32 = 1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [← refs_load,hv]
    exact h
  refine ⟨?_,?_,fun k d out => ?_,one j1 ⟨1,3,q.val⟩ ((rows j1).trans (ite_eq_left rfl)) rfl,
    one j2 ⟨1,4,q.val⟩ ((rows j2).trans ((ite_eq_right (Ne.symm ne)).trans (ite_eq_left rfl))) rfl,fun idx n1 n2 => ?_⟩
  · rw [final_cell pre eq post fne,ite_eq_left ⟨rfl,rfl⟩]
    exact word16 a0 (by omega)
  · rw [final_cell pre eq post fne,ite_eq_right fun h => fv h.2,ite_eq_left ⟨rfl,rfl⟩]
    exact word16 a1 (by omega)
  · rw [final_cell pre eq post fne,ite_eq_right fun h => out ⟨h.1,.inl (Fin.ext h.2)⟩,
      ite_eq_right fun h => out ⟨h.1,.inr (Fin.ext h.2)⟩]
  · apply BitVec.eq_of_toNat_eq
    rw [← refs_load,← refs_load,rows idx,ite_eq_right n1,ite_eq_right n2]

theorem final_ends (pre : Frame TableBytes s m0)
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame TableBytes r0 r) (ne : j1 ≠ j2) : InstalledEnds s r q j1 j2 := by
  have rows := final_open (q := q) pre eq post ne
  have hdr := final_header (q := q) eq post
  refine ⟨?_,?_,fun k n1 n2 => ?_,?_,fun p np => ?_⟩
  · rw [rows j1,ite_eq_left rfl]
    exact ⟨Nat.one_ne_zero,rfl,rfl⟩
  · rw [rows j2,ite_eq_right (Ne.symm ne),ite_eq_left rfl]
    exact ⟨Nat.one_ne_zero,rfl,rfl⟩
  · rw [rows k,ite_eq_right n1,ite_eq_right n2]
  · rw [hdr q]
    exact alloc_header q.isLt j1.isLt j2.isLt
  · rw [hdr p,alloc_headers q.isLt j1.isLt j2.isLt p fun h => np (Fin.ext h)]
    exact TableBytes.header pre p

theorem table_pipe (p : Fin 16) : Inside TableBytes (pipeAddr lm p.val) 4 := by
  have e := Direct.FsRun.pipe_nat p.isLt
  have hp := p.isLt
  unfold Inside
  rw [e]
  exact ⟨by omega,by omega,fun _ l u => .inr (.inr (.inr ⟨p,by unfold Window; omega⟩))⟩

theorem free_found {m : Ram} {a : Addr} {i k f : Nat} (hf : f < 32) (hk : i + k ≤ 32)
    (h : Kernel.Proofs.KernelObjects.FdPipe.firstFree m a i k = BitVec.ofNat 64 f) :
    memLoad m (slotAddr a (BitVec.ofNat 64 f)) 16 = 0 := by
  rcases firstFree_cases (m := m) (a := a) k i with ⟨e,_⟩ | ⟨j,_,hi,e,z,_⟩
  · rw [e] at h
    have t := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at t
    have n24 : (-24 : Addr).toNat = 2^64 - 24 := rfl
    omega
  · rw [e] at h
    have t := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at t
    have jf : j = f := by omega
    rw [← jf]
    exact z

theorem slot_fd (k : Fin 16) (d : Fin 32) :
    slotAddr (procAddr k) (BitVec.ofNat 64 d.val) = fdAddr lm k d := by
  have s := Fcntl.slot_nat k (fd_small d.isLt)
  rw [ofNat64 d.isLt] at s
  have c := fd_nat' k d
  apply BitVec.eq_of_toNat_eq
  omega

theorem start_cell {s M : Ram} (pre : Frame TableBytes s M) {k : Fin 16} {d : Fin 32}
    (z : memLoad M (slotAddr (procAddr k) (BitVec.ofNat 64 d.val)) 16 = 0) :
    memLoad s (fdAddr lm k d) 16 = 0#16 := by
  rw [slot_fd] at z
  exact (pre.load (n := 16) (table_fd k d)).symm.trans z

theorem start_row {s M : Ram} (pre : Frame TableBytes s M) {j : Fin 128}
    (z : Direct.FsRun.Create.refs M j.val = 0) : memLoad s (openFileAddr lm j.val) 32 = 0#32 :=
  (pre.load (n := 32) (table_file j)).symm.trans z

theorem start_refs {s : Ram} {j : Fin 128} (z : memLoad s (openFileAddr lm j.val) 32 = 0#32) :
    (openFile s j).refs = 0 :=
  (refs_load s j).trans (congrArg BitVec.toNat z)

theorem start_unused {s M : Ram} (pre : Frame TableBytes s M) {q : Fin 16}
    (z : Direct.FsRun.Create.used M q.val = 0) : (pipeHeader s q).used = 0 := by
  have w : memLoad s (pipeAddr lm q.val) 32 = 0 := (pre.load (n := 32) (table_pipe q)).symm.trans z
  have a0 : pipeField q.val 0 = pipeAddr lm q.val := by
    rw [Direct.FsRun.linked_pipe]
    exact BitVec.add_zero _
  rw [Kernel.Proofs.KernelObjects.FdPipe.Linked.pipeHeader_eq]
  show (memLoad s (pipeField q.val 0) 32).toNat = 0
  rw [a0]
  exact congrArg BitVec.toNat w
end

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
