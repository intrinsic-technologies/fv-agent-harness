import Kernel.Proofs.ProcRecoveryLoadCopyLoop
import Kernel.Proofs.ProcRecoveryLoadRowFrame

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure RowInput (w : InitialWorld) (r : RoleLoader.Role) (i : Fin 16)
    (s src info : Addr) (table m : Ram) : Prop where
  space : Space i m
  tables : Frame UserState.Protected table m
  module : Source.Module w r src m
  source : memLoad m (s-56) 64 = src
  dest : memLoad m (s-72) 64 = info

variable {i : Fin 16} {s src info : Addr} {x y z t : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {j : Nat} {m q a b : Ram}

theorem RowInput.after (h : Caller i s src info x) (p : RowInput w r i s src info a m)
    (f : Delta i s m b q) : RowInput w r i s src info b q :=
  ⟨f.space,f.tables,h.moduleFrame f.outside p.module,
    (f.frame.load (n := 64) (h.rowWord 56 (by decide))).trans p.source,
    (f.frame.load (n := 64) (h.rowWord 72 (by decide))).trans p.dest⟩

theorem RowInput.spill (h : Caller i s src info x) (p : RowInput w r i s src info a m)
    (fr : Frame (fun u => ¬ spills s u) m q) : Delta i s m a q :=
  localDelta h p.space p.tables (fr.mono fun _ no hit => no (.inl hit))

theorem MapExit.prepare (h : Caller i s src info x) (p : RowInput w r i s src info a m)
    (v : PhdrValid m (phAt j) (elfSrcSize m src))
    (post : MapExit i s (firstPage m j) (Check.endVal m (phAt j)) b y z)
    (prior : Delta i s m a y.ram) (f : Fields s j m y.ram) :
    Delta i s m b (errorMem s z.ram) ∧ Prepared w r i s src j m (errorMem s z.ram) := by
  have := h.low
  have er := errorFrame h z.ram
  have init := localDelta h post.change.space post.change.tables
    (er.mono (fun _ no hit => no (.inr (.inl hit))))
  have all := (prior.trans post.change.delta).trans init
  have now := p.after h all
  refine ⟨all,now.space,now.module,?_,f.frame h ?_,now.source,?_⟩
  · rw [size_frame (h.descriptorFrame all.outside) h.srcRange.2.1 h.srcRange.1]
    exact v
  · refine (post.change.frame.mono ?_).trans (er.mono ?_)
    · intro addr hp
      right
      unfold spills Window at hp
      unfold Window
      omega
    · intro addr hp bad
      unfold spills Window at hp
      unfold Window at bad
      omega
  · intro done more
    obtain ⟨small,mapped⟩ := post.current v more
    exact ⟨small,init.prior _ small mapped⟩

theorem endCopy (h : Caller i s src info x) (p : RowInput w r i s src info a m)
    (delta : Delta i s m b y.ram) (ready : Prepared w r i s src j m y.ram)
    (post : CopyExit i s (phMemsz m (phAt j)) y z) :
    Cert 12 z (fun u => Bottom i s info j u ∧ Delta i s m b u.ram) := by
  have through := delta.trans (post.change.delta h ready.space delta.tables)
  have ptr := (p.after h through).dest
  have idx := (ready.after h post.change).fields.index
  refine (status h post.toBase post.pc ptr idx).weaken ?_
  rintro t ⟨next,fr⟩
  exact ⟨next,through.trans (localDelta h through.space through.tables
    (fr.mono fun _ no hit => no (.inr hit)))⟩

def afterMapCost (m : Ram) (j : Nat) := 3 + (segmentCopyCost m j + 12)

theorem afterMap (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a m) (v : PhdrValid m (phAt j) (elfSrcSize m src))
    (post : MapExit i s (firstPage m j) (Check.endVal m (phAt j)) b y z)
    (prior : Delta i s m a y.ram) (f : Fields s j m y.ram) :
    HighCert.PublicTrack w D (journal i) (afterMapCost m j) z
      (fun u => Bottom i s info j u ∧ Delta i s m b u.ram) := by
  unfold afterMapCost
  refine (HighCert.PublicTrack.ofDirect (copyStart h post.toBase post.pc)).bind ?_
  rintro t ⟨head,mem⟩
  have state := post.prepare h p v prior f
  rw [← mem] at state
  refine (copySegment hw h head state.2).bind fun _ done => ?_
  exact .ofDirect (endCopy h p state.1 state.2 done)

end Kernel.Proofs.Direct.ProcRecovery.Load
