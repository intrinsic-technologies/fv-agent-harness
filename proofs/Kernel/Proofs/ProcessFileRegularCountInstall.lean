import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFileRegularCountRelease
import Kernel.Proofs.ProcessRegularObjectOpen

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open Kernel.Proofs.KernelObjects.FdPipe.OpenArgs (initOpenFile init_frame)
open ProcessView.Files (Description Inode)
open SlotModel.FsRun.Open
open SlotModel.FsRun.SysOpen (frameOfWrites rowKept afterApart readyApart)
open Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x y z t : View} {i k words : Nat} {p : Fin 16} {d : Fin 32}
  {rs : Direct.ProcessRun.Regs}

private theorem openIncrement (hi : i < 256) (hk : k < 128)
    (af : Mode.After x i (some k) y) :
    inoRefs y.ram i = inoRefs x.ram i + 1 := by
  let base := FsRecovery.Inode.saved (Mode.stack x) 0x123fec8 x.regs[5]
  let init := initOpenFile (Mode.arguments x i) base (ofileAddr k)
  have := inodeAddr_bounds hi
  have ea : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  have addr : (ofileAddr k).toNat = 0x211d60 + 24*k := FsRun.file_nat hk
  have first : inoRefs (Mode.stack x) i = inoRefs x.ram i :=
    (Mode.frame x).load_below (by decide) Mode.high (by omega)
  have push : inoRefs base i = inoRefs (Mode.stack x) i :=
    (FsRecovery.Inode.saved_frame Ofile.stack (Mode.stack x) x.regs[5]).load_below
      (lo := 0x629300) (by decide) (by
        intro r hr
        obtain rfl := List.mem_singleton.mp hr
        decide) (by omega)
  have fill : inoRefs init i = inoRefs base i := by
    have fr := init_frame (fr := Mode.arguments x i) (m := base) (a := ofileAddr k) (by omega)
    exact fr.load_above (hi := 0x211d60 + 24*128) (by
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      dsimp only
      omega) (by omega) (by omega)
  rw [af.ram]
  change memLoad (memStore init (inodeAddr i + 32) (inoRefs init i + 1))
    (inodeAddr i + 32) 32 = _
  rw [read_back _ _ _ (by decide) (by decide),fill,push,first]

private theorem tailRefs (hi : i < 256) (ready : Route.Ready y words i t)
    {j : Description} (post : Publish.Complete rs t p d j z) (u : Inode) :
    inoRefs z.ram u.val = inoRefs y.ram u.val := by
  have := inodeAddr_bounds u.isLt
  have ea : (inodeAddr u.val + 32).toNat = (inodeAddr u.val).toNat + 32 :=
    fieldAddr_toNat u.isLt (c := 32) (by decide)
  have last : inoRefs z.ram u.val = inoRefs t.ram u.val := by
    rw [post.ram]
    exact (Publish.frame _ _ _ _ _).load_above (Publish.low p d) (by omega) (by omega)
  rw [last]
  let zone := Window ((inodeAddr u.val).toNat + 32) 4
  have fr : Frame zone y.ram t.ram := by
    refine frameOfWrites ready.frame ?_
    intro q hq
    unfold zone Window at hq
    by_cases eq : i = u.val
    · exact readyApart hi (by omega) (by rw [eq]; omega) (by omega)
    have := inodeAddr_apart hi u.isLt eq
    exact readyApart hi (by omega) (by omega) (by omega)
  unfold inoRefs
  apply fr.load
  unfold Inside
  rw [ea]
  exact ⟨by omega,by omega,fun _ lo high => ⟨lo,high⟩⟩

private theorem installDirs (hi : i < 256) (hk : k < 128)
    (af : Mode.After x i (some k) y) (ready : Route.Ready y words i t)
    (post : Publish.Complete rs t p d ⟨k,hk⟩ z) (u : Inode) :
    dir z.ram u = dir x.ram u := by
  have keep (v : Fin 16) {off : Nat} (which : off = 688 ∨ off = 724) :
      memLoad z.ram (fieldAddr v off) 32 = memLoad x.ram (fieldAddr v off) 32 := by
    have f := field_nat v (off := off) (by omega)
    have := inodeAddr_bounds hi
    let zone := Window (0x20d210 + 912*v.val + off) 4
    have first : Frame zone x.ram y.ram := by
      refine frameOfWrites (af.frame hi) ?_
      intro q hq
      unfold zone Window at hq
      exact afterApart hi hk (by omega) (by omega) (by omega)
    have second : Frame zone y.ram t.ram := by
      refine frameOfWrites ready.frame ?_
      intro q hq
      unfold zone Window at hq
      exact readyApart hi (by omega) (by omega) (by omega)
    have third : Frame zone t.ram z.ram := by
      rw [post.ram]
      refine frameOfWrites (Publish.frame _ _ _ _ _) ?_
      intro q hq r hr
      obtain rfl := List.mem_singleton.mp hr
      unfold zone Window at hq
      dsimp only
      have := FsRecovery.descriptor_nat p d
      by_cases eq : v.val ≤ p.val <;> omega
    apply (first.trans (second.trans third)).load
    unfold Inside
    rw [f]
    exact ⟨by omega,by omega,fun _ lo high => ⟨lo,high⟩⟩
  refine sameDirs ?_ (fun v => keep v (.inr rfl)) u
  intro v
  unfold active SlotModel.Schedule.stateWord
  rw [keep v (.inl rfl)]

theorem installBoth (hi : i < 256) (success : Mode.Success rs x words i p d k z)
    (live : 4 ≤ i → inoId x.ram i ≠ 0) (old : both x.ram) : both z.ram := by
  obtain ⟨hk,h,_⟩ := installSuccess hi success
  obtain ⟨a,af,_,b,ready,post⟩ := success
  let j : Description := ⟨k,hk⟩
  have changeCount (u : Inode) :
      count z.ram u = count x.ram u + (if i = u.val then 1 else 0) := by
    have rows := exchange (desc x.ram u) (desc z.ram u) j (by
      intro l ne
      have fr := h.other l ne
      rw [descNat,descNat,rowKept fr l (fun _ lo high => ⟨lo,by omega⟩)])
    have before : desc x.ram u j = 0 := by
      unfold desc
      exact ite_eq_right (fun yes => yes.1 h.free)
    have tag : ofKind z.ram j.val = 1 ∨ ofKind z.ram j.val = 2 := by
      rw [h.tag]
      unfold Mode.kind
      split <;> decide
    have obj : (ofObj z.ram j.val).toNat = i := h.object
    have after : desc z.ram u j = if i = u.val then 1 else 0 := by
      have busy : (openFile z.ram j).refs ≠ 0 := by rw [h.refs]; decide
      unfold desc
      rw [obj]
      by_cases eq : i = u.val
      · rw [ite_eq_left eq]
        exact ite_eq_left ⟨busy,tag,eq⟩
      rw [ite_eq_right eq]
      exact ite_eq_right (fun yes => eq yes.2.2)
    rw [before,after] at rows
    unfold count
    rw [installDirs hi hk af ready post u]
    omega
  refine ⟨acquire old.1 i (fun v hv => h.id ⟨v,hv⟩) ?_ ?_ ?_,?_⟩
  · intro u high eq
    rw [eq]
    exact live (by omega)
  · intro u _ eq
    constructor
    · rw [tailRefs hi ready post u,eq]
      exact openIncrement hi hk af
    rw [changeCount,ite_eq_left eq.symm]
  · intro u _ ne
    constructor
    · rw [tailRefs hi ready post u]
      let zone := Window ((inodeAddr u.val).toNat + 32) 4
      have := inodeAddr_bounds u.isLt
      have ea : (inodeAddr u.val + 32).toNat = (inodeAddr u.val).toNat + 32 :=
        fieldAddr_toNat u.isLt (c := 32) (by decide)
      have fr : Frame zone x.ram a.ram := by
        refine frameOfWrites (af.frame hi) ?_
        intro q hq
        unfold zone Window at hq
        have := inodeAddr_apart u.isLt hi ne
        exact afterApart hi hk (by omega) (by omega) (by omega)
      unfold inoRefs
      apply fr.load
      unfold Inside
      rw [ea]
      exact ⟨by omega,by omega,fun _ lo high => ⟨lo,high⟩⟩
    rw [changeCount,ite_eq_right (Ne.symm ne),Nat.add_zero]
  · intro u high empty
    rw [h.id] at empty
    rw [h.mode]
    exact old.2 u high empty

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
