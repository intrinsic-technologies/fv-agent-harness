import Kernel.Proofs.ProcessPathSemanticsQuery
import Kernel.Proofs.ProcessPathSemanticsDomain
import Kernel.Proofs.ProcessFilesPermissions

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable {m : Ram} {a b : Addr} {raw name : List UInt8} {r n : Nat}

theorem Raw.partName (h : Raw m a raw) (le : r+n ≤ raw.length) (pos : 0 < n)
    (fit : n ≤ 60) (buf : NameBuf b) :
    Name (terminate m a b r n) b (part raw r n) := by
  have len := part_length le
  refine ⟨fun e => by rw [e] at len; simp at len; omega,by omega,?_,?_,?_⟩
  · intro mem
    exact h.clean (List.mem_of_mem_drop (List.mem_of_mem_take mem))
  · intro t ht
    exact (terminate_byte _ _ r buf fit (by omega : t < n)).trans (h.part_byte t ht)
  · rw [len]
    exact terminate_zero _ _ _ _ _

theorem Name.live (h : Name m a name) (t : Nat) (ht : t < name.length) :
    byteA m a t ≠ 0 := by
  intro zero
  have hz : name[t] = 0 := UInt8.toBitVec_inj.mp ((h.bytes t ht).symm.trans zero)
  exact h.clean (hz ▸ List.getElem_mem (l := name) ht)

private theorem firstDot {c : UInt8} {tail : List UInt8} (h : Name m a (c :: tail)) :
    memLoad m a 8 = 0x2e ↔ c = 46 := by
  have head := h.bytes 0 (by simp)
  rw [BitVec.add_zero] at head
  rw [head]
  exact UInt8.toBitVec_inj

theorem Name.kind (h : Name m a name) :
    dotKind m a = if name = [46] then 1 else if name = [46,46] then 2 else 0 := by
  match name with
  | [] => exact (h.nonempty rfl).elim
  | [c] =>
    have nul : memLoad m (a+1) 8 = 0 := h.nul
    by_cases hc : c = 46
    · rw [dotKind,ite_eq_right (not_not_intro ((firstDot h).mpr hc)),ite_eq_left nul]
      simp [hc]
    · rw [dotKind,ite_eq_left (mt (firstDot h).mp hc)]
      simp [hc]
  | c :: d :: tail =>
    have second : memLoad m (a+1) 8 = 0x2e ↔ d = 46 := by
      have eq : memLoad m (a+1) 8 = d.toBitVec := h.bytes 1 (by simp)
      rw [eq]; exact UInt8.toBitVec_inj
    have nz : memLoad m (a+1) 8 ≠ 0 := h.live 1 (by simp)
    have final : memLoad m (a+2) 8 = 0 ↔ tail = [] := by
      cases tail with
      | nil => exact iff_of_true h.nul rfl
      | cons x xs => exact iff_of_false (h.live 2 (by simp)) (by simp)
    by_cases hc : c = 46
    · rw [dotKind,ite_eq_right (not_not_intro ((firstDot h).mpr hc)),ite_eq_right nz]
      by_cases hd : d = 46
      · rw [ite_eq_right (not_not_intro (second.mpr hd))]
        by_cases endName : tail = []
        · rw [ite_eq_left (final.mpr endName)]
          simp [hc,hd,endName]
        · rw [ite_eq_right (mt final.mp endName)]
          simp [hc,hd,endName]
      · rw [ite_eq_left (mt second.mp hd)]
        simp [hc,hd]
    · rw [dotKind,ite_eq_left (mt (firstDot h).mp hc)]
      simp [hc]

theorem Name.compare (h : Name m b name) {fuel k : Nat}
    (ok : ksRes m a b fuel k = 1) :
    ∀ t, k ≤ t → t ≤ name.length → byteA m a t = byteA m b t := by
  induction fuel generalizing k with
  | zero => rw [ksRes] at ok; contradiction
  | succ fuel ih =>
    rw [ksRes] at ok
    by_cases eq : byteA m a k = byteA m b k
    · rw [ite_eq_right (not_not_intro eq)] at ok
      intro t lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · exact eq
      have live : byteA m a k ≠ 0 := by rw [eq]; exact h.live _ (by omega)
      rw [ite_eq_right live,ite_eq_right (by have := h.bound; omega)] at ok
      exact ih ok t lt hi
    · rw [ite_eq_left eq] at ok; contradiction

theorem scan_hit {cur : BitVec 32} {j i fuel : Nat} (hi : i < 256)
    (hit : scanRes m cur a fuel i = some j) :
    i ≤ j ∧ j < 256 ∧ Matched m cur a j := by
  induction fuel generalizing i with
  | zero => rw [scanRes] at hit; contradiction
  | succ fuel ih =>
    rw [scanRes] at hit
    split at hit
    · cases hit; exact ⟨Nat.le_refl _,hi,by assumption⟩
    · split at hit
      · contradiction
      obtain ⟨le,rest⟩ := ih (by omega) hit
      exact ⟨by omega,rest⟩

end Kernel.Proofs.Direct.ProcessPath

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable {m y z : Ram} {a : Addr} {name : List UInt8} {cur : BitVec 32}
  {u p : Inode} {base : Path}

theorem fieldName (agree : MetaAgree m y) (frame : Frame Inodes y z)
    {k : Nat} (hk : k ≤ 60) :
    ramReadByte m (inode u + BitVec.ofNat 64 (40+k)) =
      storedByte (byteA z (nameField u.val) k) 0 := by
  have eq : nameField u.val + bump k = inodeAddr u.val + BitVec.ofNat 64 (40+k) := by
    unfold nameField bump
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [inodes_field frame u.isLt (by omega : k < 64),byteA,eq,
    ← agree.ino _ u.isLt (40+k) 8 (by omega)]
  have load := storedByte_memLoad m (inodeAddr u.val + BitVec.ofNat 64 (40+k)) (n := 8) 0 (by decide)
  rw [BitVec.add_zero] at load
  exact load.symm

private theorem stored (b : UInt8) : storedByte b.toBitVec 0 = b := by
  apply UInt8.toNat_inj.mp
  simp [storedByte]

theorem Name.inode (h : Name z a name) (agree : MetaAgree m y) (frame : Frame Inodes y z)
    (ok : ksRes z (nameField u.val) a 64 0 = 1) : nameAt m u name := by
  have eq := h.compare ok
  have bound := h.bound
  refine ⟨bound,h.clean,?_,?_⟩
  · rw [fieldName agree frame bound,eq _ (Nat.zero_le _) (Nat.le_refl _)]
    exact (congrArg (fun v : BitVec 8 => storedByte v 0) h.nul).trans rfl
  · intro t ht
    rw [fieldName agree frame (by omega : t ≤ 60),eq t (Nat.zero_le _) (Nat.le_of_lt ht)]
    exact (congrArg (fun v : BitVec 8 => storedByte v 0) (h.bytes t ht)).trans (stored _)

theorem directory (agree : MetaAgree m y) (idx : p.val = cur.toNat) (dir : curIsDir y cur.toNat) :
    mode m p &&& 0o170000 = 0o40000 := by
  rw [ProcessFiles.mode_read, agree.mode p.isLt,idx]
  have eq := congrArg BitVec.toNat dir
  rw [BitVec.toNat_and] at eq
  exact eq

theorem scan_child (links : Links m) (agree : MetaAgree m y) (frame : Frame Inodes y z)
    (nm : Name z a name) (idx : p.val = cur.toNat) (dir : curIsDir y cur.toNat)
    (prior : AtPath m base p) {j : Nat} (hit : scanRes z cur a 255 1 = some j) :
    ∃ u : Inode, u.val = j ∧ AtPath m (base ++ [name]) u := by
  obtain ⟨lo,hi,⟨id,linked,up⟩,same⟩ := scan_hit (by decide) hit
  let u : Inode := ⟨j,hi⟩
  have nz : u ≠ 0 := fun eq => by
    have zero : j = 0 := congrArg Fin.val eq
    omega
  rw [inodes_id frame hi,← agree.id hi] at id
  rw [inodes_nlink frame hi,← agree.nlink hi] at linked
  rw [inodes_parent frame hi,← agree.parent hi] at up
  refine ⟨u,rfl,.child prior (directory agree idx dir) nz ?_ ?_ ?_ (nm.inode agree frame same)⟩
  · rw [ProcessFiles.generation_read]
    exact id
  · apply UInt32.toBitVec_inj.mp
    rw [ProcessFiles.nlink_read]
    exact links.single u nz id linked
  · rw [ProcessFiles.parent_read]
    exact (congrArg BitVec.toNat up).trans idx.symm

end Kernel.Proofs.Direct.ProcessPath

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m y z : Ram} {a b : Addr} {name : List UInt8} {cur : BitVec 32} {u : Inode}
  {k n : Nat}

private theorem storedBits (v : BitVec 8) : (storedByte v 0).toBitVec = v :=
  BitVec.extractLsb'_eq_self

theorem Name.matching (nm : Name z a name) (agree : MetaAgree m y) (fr : Frame Inodes y z)
    (read : nameAt m u name) : ksRes z (nameField u.val) a 64 0 = 1 := by
  have eq : ∀ k, k ≤ name.length → byteA z (nameField u.val) k = byteA z a k := by
    intro k le
    have atK := fieldName (u := u) agree fr (Nat.le_trans le nm.bound)
    rw [← storedBits (byteA z (nameField u.val) k),← atK]
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · rw [read.2.2.1]
      exact nm.nul.symm
    · rw [read.2.2.2 k lt]
      exact (nm.bytes k lt).symm
  have size := nm.bound
  suffices ∀ fuel k, k ≤ name.length → 64 ≤ k + fuel →
      ksRes z (nameField u.val) a fuel k = 1 from this 64 0 (Nat.zero_le _) (by decide)
  intro fuel
  induction fuel with
  | zero => intro k le left; omega
  | succ fuel ih =>
    intro k le left
    rw [ksRes,ite_eq_right (not_not_intro (eq k le)),eq k le]
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · have zero : byteA z a name.length = 0 := nm.nul
      rw [ite_eq_left zero]
    · rw [ite_eq_right (nm.live k lt),ite_eq_right (by omega)]
      exact ih _ lt (by omega)

private theorem skipped {j : Nat} (hi : j < 256) (matched : Matched z cur a j) :
    ∀ fuel i, i ≤ j → 256 ≤ i + fuel → scanRes z cur a fuel i ≠ none := by
  intro fuel
  induction fuel with
  | zero => intro i le left; omega
  | succ fuel ih =>
    intro i le left
    rw [scanRes]
    split
    · exact nofun
    · rename_i no
      have lt : i < j := Nat.lt_of_le_of_ne le (fun e => no (e.symm ▸ matched))
      rw [ite_eq_right (by omega)]
      exact ih _ lt (by omega)

theorem Name.absent (nm : Name z a name) (agree : MetaAgree m y) (fr : Frame Inodes y z)
    (miss : scanRes z cur a 255 1 = none) : Absent m cur.toNat name := by
  intro u nz gen live parent' read
  have lo : 1 ≤ u.val := Nat.pos_of_ne_zero (fun e => nz (Fin.ext e))
  refine skipped (z := z) (cur := cur) (a := a) u.isLt ?_ 255 1 lo (by decide) miss
  refine ⟨⟨?_,?_,?_⟩,nm.matching agree fr read⟩
  · rw [inodes_id fr u.isLt,← agree.id u.isLt]
    rwa [ProcessFiles.generation_read] at gen
  · rw [inodes_nlink fr u.isLt,← agree.nlink u.isLt,← ProcessFiles.nlink_read]
    exact fun zero => live (UInt32.toBitVec_inj.mp zero)
  · rw [inodes_parent fr u.isLt,← agree.parent u.isLt]
    rw [ProcessFiles.parent_read] at parent'
    exact BitVec.eq_of_toNat_eq parent'

theorem Name.found (nm : Name z a name) (agree : MetaAgree m y) (fr : Frame Inodes y z)
    (hit : scanRes z cur a 255 1 = some u.val) : Found m cur.toNat name u := by
  obtain ⟨lo,hi,⟨id,linked,up⟩,same⟩ := scan_hit (by decide) hit
  rw [inodes_id fr hi,← agree.id hi] at id
  rw [inodes_nlink fr hi,← agree.nlink hi] at linked
  rw [inodes_parent fr hi,← agree.parent hi] at up
  refine ⟨?_,?_,?_,?_,nm.inode agree fr same⟩
  · intro zero
    rw [zero] at lo
    exact absurd lo (by decide)
  · rwa [ProcessFiles.generation_read]
  · intro zero
    apply linked
    rw [← ProcessFiles.nlink_read,zero]
    rfl
  · rw [ProcessFiles.parent_read,up]

end Kernel.Proofs.Direct.ProcessPath

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def AtIndex (x y : View) (i : Fin 16) (j : Nat) (cur : BitVec 32) (k : Nat) : Prop :=
  ∀ {m raw path}, Query x y i j m raw path →
    ∃ (base : Path) (u : Inode), AtPath m base u ∧ u.val = cur.toNat ∧
      path = normalized base (raw.drop k)

structure Parsed (x y : View) (i : Fin 16) (j : Nat) (cur : BitVec 32) (k r n : Nat) : Prop where
  prior : AtIndex x y i j cur k
  sl : Slashes y.ram x.regs[2] k r
  comp : Component y.ram x.regs[2] r n
  limit : r+n ≤ j
  pos : 0 < n
  fit : n ≤ 60
  buf : NameBuf x.regs[9]
  dir : curIsDir x.ram cur.toNat

abbrev parsedRam (x y : View) (r n : Nat) := terminate y.ram x.regs[2] x.regs[9] r n
abbrev kind (x y : View) (r n : Nat) := dotKind (parsedRam x y r n) x.regs[9]

variable {x y : View} {i : Fin 16} {j k r n t : Nat} {cur : BitVec 32} {s ret : Addr}
    {m : Ram} {raw : List UInt8} {path : Path}

theorem initial : AtIndex x y i j (start x y i) 0 := by
  intro m raw path q
  simpa only [List.drop_zero] using q.initial

theorem Parsed.read (p : Parsed x y i j cur k r n) (q : Query x y i j m raw path) :
    Name (parsedRam x y r n) x.regs[9] (part raw r n) ∧
    ∃ (base : Path) (u : Inode), AtPath m base u ∧ u.val = cur.toNat ∧
      path = normalized (advance base (part raw r n)) (raw.drop (r+n)) := by
  have lim : r+n ≤ raw.length := q.len.symm ▸ p.limit
  obtain ⟨base,u,prev,ix,pathEq⟩ := p.prior q
  exact ⟨q.data.partName lim p.pos p.fit p.buf,base,u,prev,ix,
    pathEq.trans ((q.data.slashes p.sl (by omega) _).trans (q.data.component p.comp lim base))⟩

theorem Parsed.dot (p : Parsed x y i j cur k r n) (one : kind x y r n = 1) :
    AtIndex x y i j cur (r+n) := by
  intro m raw path q
  obtain ⟨nm,base,u,prev,ix,eq⟩ := p.read q
  rw [kind,nm.kind] at one
  have dot : part raw r n = [46] := by split at one <;> first | assumption | split at one <;> contradiction
  exact ⟨base,u,prev,ix,by simpa [advance,dot] using eq⟩

theorem Parsed.up (p : Parsed x y i j cur k r n) (two : kind x y r n = 2) :
    AtIndex x y i j (inoParent x.ram cur.toNat) (r+n) := by
  intro m raw path q
  obtain ⟨nm,base,u,prev,ix,eq⟩ := p.read q
  rw [kind,nm.kind] at two
  have dots : part raw r n = [46,46] := by
    split at two
    · contradiction
    split at two <;> first | assumption | contradiction
  obtain ⟨v,idx,atParent⟩ := parentAt q.links prev
  rw [q.agree.parent u.isLt,ix] at idx
  exact ⟨_,v,atParent,idx,by simpa [advance,dots] using eq⟩

theorem Parsed.ordinary (p : Parsed x y i j cur k r n) (q : Query x y i j m raw path)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2) :
    Name (parsedRam x y r n) x.regs[9] (part raw r n) ∧
    ∃ (base : Path) (u : Inode), AtPath m base u ∧ u.val = cur.toNat ∧
      path = normalized (base ++ [part raw r n]) (raw.drop (r+n)) := by
  obtain ⟨nm,base,u,prev,ix,eq⟩ := p.read q
  rw [kind,nm.kind] at one two
  have ne : part raw r n ≠ [46] := fun h => one (ite_eq_left h)
  rw [ite_eq_right ne] at two
  have nd : part raw r n ≠ [46,46] := fun h => two (ite_eq_left h)
  rw [advance,ite_eq_right (fun h => h.elim nm.nonempty ne),ite_eq_right nd] at eq
  exact ⟨nm,base,u,prev,ix,eq⟩

theorem Parsed.inodes (p : Parsed x y i j cur k r n) (E : Env x y s ret i j) :
    Frame Inodes x.ram (parsedRam x y r n) := by
  have lo := E.st.lo
  have nb := E.name.1
  have buf := E.buf.1
  have after := terminate_frame y.ram x.regs[2] r E.name p.fit
  refine (E.copied.frame.mono ?_).trans (after.mono ?_)
  · intro a ha
    unfold OutsideCopy Window
    unfold Inodes Window at ha
    omega
  · intro a ha
    unfold Window
    unfold Inodes Window at ha
    omega

theorem Parsed.found (p : Parsed x y i j cur k r n) (E : Env x y s ret i j)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (hit : scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = some t) :
    AtIndex x y i j (BitVec.ofNat 32 t) (r+n) := by
  intro m raw path q
  obtain ⟨nm,base,u,prev,ix,eq⟩ := p.ordinary q one two
  obtain ⟨v,vt,child⟩ := scan_child q.links q.agree (p.inodes E) nm ix p.dir prev hit
  exact ⟨_,v,child,by rw [BitVec.toNat_ofNat,← vt,Nat.mod_eq_of_lt (by have := v.isLt; omega)],eq⟩

theorem AtIndex.last (p : AtIndex x y i j cur k) (sl : Slashes y.ram x.regs[2] k j)
    (q : Query x y i j m raw path) : ∃ u : Inode, u.val = cur.toNat ∧ AtPath m path u := by
  obtain ⟨base,u,prev,ix,eq⟩ := p q
  rw [q.data.slashes sl (Nat.le_of_eq q.len.symm),← q.len,List.drop_length,normalized_empty] at eq
  exact ⟨u,ix,eq.symm ▸ prev⟩

theorem finalSlashes (E : Env x y s ret i j) (sl : Slashes y.ram x.regs[2] k t)
    (le : t ≤ j) (last : finalFlag y.ram x.regs[2] t = 1) :
    Slashes y.ram x.regs[2] k j := by
  unfold finalFlag at last
  split at last
  · rename_i zero
    exact (E.nul.test le).mp zero ▸ sl
  · contradiction

end Kernel.Proofs.Direct.ProcessPath

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {x y : View} {i : Fin 16} {j k r n : Nat} {cur v : BitVec 32}

def ScanResult (x y : View) (r n : Nat) (cur v : BitVec 32) : Prop :=
  (v = 0xffffffff ∧ scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = none) ∨
  (v.toNat < 256 ∧ scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = some v.toNat)

theorem Parsed.physicalName (p : Parsed x y i j cur k r n) :
    ∃ name, Name (parsedRam x y r n) x.regs[9] name ∧ name.length = n := by
  let name := List.ofFn fun t : Fin n =>
    UInt8.ofBitVec (memLoad y.ram (x.regs[2]+bump (r+t.val)) 8)
  have len : name.length = n := List.length_ofFn
  have same (t : Nat) (lt : t < name.length) :
      name[t].toBitVec = memLoad y.ram (x.regs[2]+bump (r+t)) 8 :=
    congrArg UInt8.toBitVec (List.getElem_ofFn lt)
  refine ⟨name,⟨List.length_pos_iff.mp (by rw [len]; exact p.pos),
    by rw [len]; exact p.fit,?_,?_,?_⟩,len⟩
  · intro mem
    obtain ⟨t,lt,zero⟩ := List.mem_iff_getElem.mp mem
    apply (p.comp.bytes t (by omega)).1
    exact (same t lt).symm.trans (congrArg UInt8.toBitVec zero)
  · intro t lt
    exact (terminate_byte _ _ r p.buf p.fit (by omega : t < n)).trans (same t lt).symm
  · rw [len]
    exact terminate_zero _ _ _ _ _

theorem Parsed.scanPost {s ret : Addr} (p : Parsed x y i j cur k r n) (E : Env x y s ret i j)
    (scan : ScanResult x y r n cur v) (z : View)
    (dir : memLoad z.ram x.regs[1] 32 = cur)
    (ino : memLoad z.ram x.regs[8] 32 = v)
    (kept : ∀ t, t ≤ n → byteA z.ram x.regs[9] t = byteA (parsedRam x y r n) x.regs[9] t) :
    DomainPost x z := by
  obtain ⟨name,nm,len⟩ := p.physicalName
  have result : Name z.ram x.regs[9] name :=
    ⟨nm.nonempty,nm.bound,nm.clean,fun t ht =>
      (kept t (by omega)).trans (nm.bytes t ht),(kept _ (Nat.le_of_eq len)).trans nm.nul⟩
  constructor
  · intro _ miss
    refine ⟨name,result,?_⟩
    intro m agree
    rw [dir]
    rw [ino] at miss
    rcases scan with ⟨_,empty⟩ | ⟨small,_⟩
    · exact nm.absent agree (p.inodes E) empty
    · rw [miss] at small
      exact absurd small (by decide)
  · intro _ _
    refine ⟨name,result,?_⟩
    intro m agree u eq
    rw [dir]
    rw [ino] at eq
    rcases scan with ⟨miss,_⟩ | ⟨_,hit⟩
    · rw [miss] at eq
      change u.val = 4294967295 at eq
      have := u.isLt
      omega
    · rw [← eq] at hit
      exact nm.found agree (p.inodes E) hit

end Kernel.Proofs.Direct.ProcessPath

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure Answer (x y : View) (i : Fin 16) (j : Nat) (out : Ram) : Prop where
  domain : ∀ z : View, z.ram = out → DomainPost x z
  lookup : ∀ {m raw path}, Query x y i j m raw path → ∀ z : View, z.ram = out →
    Lookup m path z x.regs[1] x.regs[8] x.regs[9]

variable {x y z : View} {i : Fin 16} {j k r n t : Nat} {cur : BitVec 32} {s ret : Addr}
    {out : Ram} {raw : List UInt8}

theorem AtIndex.answer (p : AtIndex x y i j cur k) (sl : Slashes y.ram x.regs[2] k j)
    (small : cur.toNat < 256)
    (ino : memLoad out x.regs[8] 32 = cur) (nul : memLoad out x.regs[9] 8 = 0) :
    Answer x y i j out := by
  constructor
  · intro z ram
    refine ⟨?_,fun _ ne => (ne (by rw [ram,nul])).elim⟩
    intro _ miss
    rw [ram,ino] at miss
    rw [miss] at small
    exact absurd small (by decide)
  intro m raw path q z ram
  obtain ⟨v,idx,lookup⟩ := p.last sl q
  refine ⟨?_,?_,fun ne => (ne (by rw [ram,nul])).elim⟩
  · intro u eq
    rw [ram,ino,← idx] at eq
    exact (Fin.ext eq : u = v).symm ▸ lookup
  · intro bad
    rw [ram,ino] at bad
    rw [bad] at idx
    have small := v.isLt
    change v.val = 4294967295 at idx
    omega

def output (x : View) (m : Ram) (dir ino : BitVec 32) :=
  memStore (memStore m x.regs[1] dir) x.regs[8] ino

theorem savedName (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (kept : Frame (SlotModel.FsRun.Resolve.Kept s) (setupRam z s cur) out) (v : BitVec 32)
    (fit : n ≤ 60) (t : Nat) (ht : t ≤ n) :
    byteA (output x out cur v) x.regs[9] t = byteA (parsedRam x y r n) x.regs[9] t := by
  have st := E.st.lo
  have hi := E.st.hi
  have lo := E.name.1
  have buf := E.name.2
  have addr : (x.regs[9]+bump t).toNat = x.regs[9].toNat+t := addr_sum _ _ (by omega)
  have dir := E.out.dirLo
  have ino := E.out.inoLo
  have d := E.out.dirHi
  have o := E.out.inoHi
  have read := kept.load (a := x.regs[9]+bump t) (n := 8)
    ⟨by omega,by omega,fun _ _ _ => by
      unfold SlotModel.FsRun.Resolve.Kept SlotModel.FsRun.Resolve.Outside Window
      omega⟩
  have same := (h.same E fit).name t ht
  unfold output byteA
  rw [read_past (l := 32) _ _ _ _ 8 (by unfold Separate; omega),
    read_past (l := 32) _ _ _ _ 8 (by unfold Separate; omega),read]
  exact same.symm

theorem Parsed.answer (p : Parsed x y i j cur k r n) (E : Env x y s ret i j)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (h : Mid x y s ret cur r n 1 z)
    (kept : Frame (SlotModel.FsRun.Resolve.Kept s) (setupRam z s cur) out)
    (v : BitVec 32)
    (scan : ScanResult x y r n cur v)
    (present : v = 0xffffffff ∨ AtIndex x y i j v (r+n)) :
    Answer x y i j (output x out cur v) := by
  constructor
  · intro w ram
    refine p.scanPost E scan w ?_ ?_ ?_
    · rw [ram,output,read_past (l := 32) _ _ _ _ 32 E.inoDir,
        read_back (k := 32) _ _ _ (by decide) (by decide)]
    · rw [ram,output,read_back (k := 32) _ _ _ (by decide) (by decide)]
    · rw [ram]
      exact savedName E h kept v p.fit
  intro m raw path q w ram
  have named : Named m path w x.regs[1] x.regs[9] := by
    obtain ⟨nm,base,u,prev,ix,eq⟩ := p.ordinary q one two
    rw [q.data.slashes sl (Nat.le_of_eq q.len.symm),← q.len,List.drop_length,
      normalized_empty] at eq
    have limit : r+n ≤ raw.length := by rw [q.len]; exact p.limit
    have len := part_length limit
    refine ⟨u,part raw r n,base,eq,prev,directory q.agree ix p.dir,?_,nm.nonempty,nm.bound,
      nm.clean,?_,?_⟩
    · rw [ram,output,read_past (l := 32) _ _ _ _ 32 E.inoDir,
        read_back (k := 32) _ _ _ (by decide) (by decide)]
      exact ix
    · intro t ht
      rw [ram]
      exact (savedName E h kept v p.fit t (by omega)).trans (nm.bytes t ht)
    · rw [ram]
      exact (savedName E h kept v p.fit _ (Nat.le_of_eq len)).trans nm.nul
  refine ⟨?_,fun _ => named,fun _ => named⟩
  intro u eq
  rw [ram,output,read_back (k := 32) _ _ _ (by decide) (by decide)] at eq
  rcases present with miss | found
  · rw [miss] at eq
    change u.val = 4294967295 at eq
    have := u.isLt
    omega
  obtain ⟨d,id,look⟩ := found.last sl q
  exact (Fin.ext (eq.trans id.symm) : u = d).symm ▸ look

end Kernel.Proofs.Direct.ProcessPath
