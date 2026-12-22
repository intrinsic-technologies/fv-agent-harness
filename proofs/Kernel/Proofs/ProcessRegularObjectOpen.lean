import Kernel.Proofs.ProcessRegularObjectInstall
import Kernel.Proofs.FsSyscallOpenChannels

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.FsRun.Open
open SlotModel.DwordCompare.Write (position)
open SlotModel.FsRun.SysOpen (frameOfWrites rowKept afterApart readyApart)
open ProcessView.Files (Description Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m n : Ram} {o : Description} {u : Inode}
  {x y z t : View} {i k count : Nat} {p : Fin 16} {d : Fin 32} {rs : Direct.ProcessRun.Regs}

private def region (o : Description) := Window (0x211d60 + 24*o.val) 24

private theorem insideRow (o : Description) : Inside (region o) (ofileAddr o.val) 24 := by
  have eq : (ofileAddr o.val).toNat = 0x211d60 + 24*o.val := FsRun.file_nat o.isLt
  unfold Inside region Window
  rw [eq]
  exact ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩

private theorem sameRow (fr : Frame (region o) m n) : openFile n o = openFile m o :=
  rowKept fr o (fun _ lo hi => ⟨lo,by omega⟩)

private theorem publication (h : Publish.Complete rs y p d o z) :
    Frame (fun q : Addr => 0x211d60 ≤ q.toNat) y.ram z.ram := by
  rw [h.ram]
  refine frameOfWrites (Publish.frame _ _ _ _ _) ?_
  intro q lo r hr
  exact .inr (Nat.le_trans (Publish.low p d r hr) lo)

private theorem rowsAfter (hi : i < 256) (ready : Route.Ready y count i t)
    (post : Publish.Complete rs t p d o z) (j : Description) :
    Frame (region j) y.ram z.ram := by
  refine (frameOfWrites (P := region j) ready.frame ?_).trans ((publication post).mono ?_)
  · intro q hq r hr
    have := (Route.range hi r hr).1
    unfold region Window at hq
    exact .inl (by omega)
  · intro q hq
    unfold region Window at hq
    change 0x211d60 ≤ q.toNat
    omega

private theorem otherRow (hi : i < 256) (hk : k < 128)
    (af : Mode.After x i (some k) y) (j : Description) (ne : j ≠ ⟨k,hk⟩) :
    Frame (region j) x.ram y.ram := by
  have diff : j.val ≠ k := fun h => ne (Fin.ext h)
  refine frameOfWrites (af.frame hi) ?_
  intro q hq
  have := inodeAddr_bounds hi
  unfold region Window at hq
  exact afterApart hi hk (by omega) (by omega) (by omega)

private theorem selected (hi : i < 256) (hk : k < 128) (af : Mode.After x i (some k) y)
    (later : Frame (region ⟨k,hk⟩) y.ram z.ram) :
    (openFile x.ram ⟨k,hk⟩).refs = 0 ∧ (openFile z.ram ⟨k,hk⟩).refs = 1 ∧
      ofKind z.ram k = (Mode.kind (Mode.bits x.ram i)).setWidth 32 ∧
      (ofObj z.ram k).toNat = i ∧ position z.ram ⟨k,hk⟩ = 0 := by
  let j : Description := ⟨k,hk⟩
  obtain ⟨e,entry,effect⟩ := af.effect
  have saved : Frame (region j) x.ram e.ram := by
    rw [entry.ram]
    refine frameOfWrites (Mode.frame x) ?_
    intro q hq r hr
    have := Mode.high r hr
    change Window (0x211d60 + 24*k) 24 q at hq
    unfold Window at hq
    exact .inl (by omega)
  obtain ⟨free,row⟩ := effect.row hi (k := j) rfl
  rw [sameRow saved] at free
  have refs : (openFile z.ram j).refs = 1 := by
    rw [sameRow later,row]
  let base := FsRecovery.Inode.saved (Mode.stack x) 0x123fec8 x.regs[5]
  let init := KernelObjects.FdPipe.OpenArgs.initOpenFile (Mode.arguments x i) base (ofileAddr k)
  have before : Frame (region j) init y.ram := by
    rw [af.ram]
    change Frame (region j) init (Ofile.addRef init i)
    refine frameOfWrites (Ofile.addRefFrame hi init) ?_
    intro q hq r hr
    obtain rfl := List.mem_singleton.mp hr
    have := inodeAddr_bounds hi
    change Window (0x211d60 + 24*k) 24 q at hq
    unfold Window at hq
    exact .inl (by dsimp only; omega)
  have fr := before.trans later
  have area := insideRow j
  obtain ⟨_,tag,obj⟩ := KernelObjects.FdPipe.OpenArgs.init_fields (Mode.arguments x i) base (ofileAddr k)
  have idx : ofObj z.ram k = BitVec.ofNat 32 i :=
    (fr.load (n := 32) (area.sub 8 4 (by decide))).trans obj
  have pos : position init j = 0 := by
    unfold position init KernelObjects.FdPipe.OpenArgs.initOpenFile
    exact read_back _ _ _ (by decide) (by decide)
  refine ⟨free,refs,(fr.load (n := 32) (area.sub 4 4 (by decide))).trans tag,?_,
    (fr.load (n := 64) (area.sub 16 8 (by decide))).trans pos⟩
  rw [idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem fields (hi : i < 256) (hk : k < 128) (af : Mode.After x i (some k) y)
    (ready : Route.Ready y count i t) (post : Publish.Complete rs t p d ⟨k,hk⟩ z)
    (v : Inode) :
    inoMode z.ram v.val = inoMode x.ram v.val ∧ inoId z.ram v.val = inoId x.ram v.val ∧
    (inoSize z.ram v.val = inoSize x.ram v.val ∨ (v = ⟨i,hi⟩ ∧ inoSize z.ram v.val = 0)) := by
  let head := Window (inodeAddr v.val).toNat 20
  have bounds := inodeAddr_bounds v.isLt
  have area : Inside head (inodeAddr v.val) 20 :=
    ⟨by omega,by omega,fun _ lo up => ⟨lo,up⟩⟩
  have first : Frame head x.ram y.ram := by
    refine frameOfWrites (af.frame hi) ?_
    intro q hq
    unfold head Window at hq
    by_cases eq : i = v.val
    · exact afterApart hi hk (by omega) (by rw [eq]; omega) (by omega)
    have := inodeAddr_apart hi v.isLt eq
    exact afterApart hi hk (by omega) (by omega) (by omega)
  have last : Frame head t.ram z.ram := by
    refine (publication post).mono ?_
    intro q hq
    unfold head Window at hq
    change 0x211d60 ≤ q.toNat
    omega
  let keep := fun q : Addr => head q ∧
    (i ≠ v.val ∨ q.toNat < (inodeAddr v.val).toNat + 8 ∨
      (inodeAddr v.val).toNat + 16 ≤ q.toNat)
  have mid : Frame keep y.ram t.ram := by
    refine frameOfWrites ready.frame ?_
    rintro q ⟨hq,off⟩
    unfold head Window at hq
    by_cases eq : i = v.val
    · exact readyApart hi (by omega) (by rw [eq]; omega) (by omega)
    have := inodeAddr_apart hi v.isLt eq
    exact readyApart hi (by omega) (by omega) (by omega)
  have all : Frame keep x.ram z.ram :=
    ((first.mono (Q := keep) fun _ h => h.1).trans mid).trans (last.mono (Q := keep) fun _ h => h.1)
  have mask : Inside keep (inodeAddr v.val + 16) 4 := by
    have addr : (inodeAddr v.val + 16).toNat = (inodeAddr v.val).toNat + 16 :=
      fieldAddr_toNat v.isLt (c := 16) (by decide)
    exact ⟨by omega,by omega,fun q lo up =>
      ⟨area.2.2 q (by omega) (by omega),.inr (.inr (by omega))⟩⟩
  have ident : Inside keep (inodeAddr v.val) 8 :=
    ⟨by omega,by omega,fun q lo up => ⟨area.2.2 q lo (by omega),.inr (.inl up)⟩⟩
  refine ⟨all.load (n := 32) mask,all.load (n := 64) ident,?_⟩
  by_cases eq : i = v.val
  · have size : inoSize z.ram v.val = inoSize t.ram v.val :=
      last.load (n := 64) (area.sub 8 8 (by decide))
    have effect := ready.effects
    split at effect
    · right
      refine ⟨Fin.ext eq.symm,?_⟩
      rw [size,← eq]
      exact effect.size
    · left
      rw [size,effect]
      exact first.load (n := 64) (area.sub 8 8 (by decide))
  exact .inl (all.load (n := 64) ((area.sub 8 8 (by decide)).mono fun _ hp => ⟨hp,.inl eq⟩))

theorem Installed.row (h : Installed m n o u) (node : Node m u) : Row n o u := by
  unfold Row
  rw [h.tag,h.mode,h.offset]
  unfold Mode.kind Mode.bits
  rcases node with file | ⟨dir,_⟩
  · rw [file]
    decide
  · rw [dir]
    decide

theorem Installed.tables (h : Installed m n o u) (node : Node m u)
    (old : Tables m) : Tables n := by
  constructor
  · intro v live
    rw [h.id] at live
    unfold Node
    rw [h.mode]
    rcases old.nodes v live with file | ⟨dir,empty⟩
    · exact .inl file
    refine .inr ⟨dir,?_⟩
    rcases h.size v with eq | ⟨_,zero⟩
    · exact eq.trans empty
    exact zero
  · intro j busy v obj
    by_cases eq : j = o
    · subst j
      have same : u = v := Fin.ext (h.object.symm.trans obj)
      rw [← same]
      exact h.row node
    have fr : Frame (region j) m n := h.other j eq
    have tag : ofKind n j.val = ofKind m j.val :=
      fr.load (n := 32) ((insideRow j).sub 4 4 (by decide))
    have idx : ofObj n j.val = ofObj m j.val :=
      fr.load (n := 32) ((insideRow j).sub 8 4 (by decide))
    have pos : position n j = position m j :=
      fr.load (n := 64) ((insideRow j).sub 16 8 (by decide))
    rw [sameRow fr] at busy
    rw [idx] at obj
    unfold Row
    rw [tag,pos,h.mode]
    exact old.rows j busy v obj

theorem installSuccess : InstallSuccess := by
  intro rs x count i p d k z hi success
  obtain ⟨y,af,hk,t,ready,post⟩ := success
  have later := rowsAfter hi ready post
  have nodes := fields hi hk af ready post
  obtain ⟨free,refs,tag,obj,pos⟩ := selected hi hk af (later ⟨k,hk⟩)
  have h : Installed x.ram z.ram ⟨k,hk⟩ ⟨i,hi⟩ :=
    ⟨free,refs,tag,obj,pos,fun j ne => (otherRow hi hk af j ne).trans (later j),
      fun v => (nodes v).1,fun v => (nodes v).2.1,fun v => (nodes v).2.2⟩
  exact ⟨hk,h,fun node => ⟨h.row node,h.tables node⟩⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular
