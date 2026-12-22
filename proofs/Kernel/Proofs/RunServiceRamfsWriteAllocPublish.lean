import Kernel.Proofs.RunServiceRamfsWriteAllocRestore

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z t : View} {s : Addr} {i k d : Nat} {w : InitialWorld} {C : Prop}
  {K : Addr → Prop} {m : Ram}

def publish (m : Ram) (i idx d : Nat) : Ram := memStore m (blkAddr i idx) (blockEntry d)

theorem slotStore (safe : Away w K) (h : ReadyBlock x s k d 0x20374c t)
    (ptr : t.regs[1] = blkAddr i (blockIndex x.regs[6] k))
    (val : t.regs[0].setWidth 32 = blockEntry d)
    (hi : i < 256) (idx : blockIndex x.regs[6] k < 2048) :
    Track w C K 1 t (fun v => ReadyBlock x s k d 0x20374e v ∧
      v.ram = publish t.ram i (blockIndex x.regs[6] k) d) := by
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  apply HighCert.ATrackTP.atPc h.pc
  refine HighCert.ATrackTP.issue ip20374c rfl ?_ ?_
    (tame_auto ip20374c rfl mxField_rfl) (fun _ => ?_)
  · direct_regs [Form.store32,ptr]
    exact metaArea (by omega) (by omega)
  · intro sample
    direct_regs [Form.store32,ptr]
    exact SysTransition.storeOK (metaAway safe (by omega) (by omega))
  direct_regs [Form.store32,ptr,val]
  exact .done ⟨⟨⟨h.sp,h.bp,h.offset,h.count,h.limit,h.upper⟩,rfl,h.dx,h.bx,h.len⟩,rfl⟩

theorem reloadCopy (h : ReadyBlock x s k d 0x20374e t)
    (saved : SavedCursor x s i k t.ram) (st : Stack s) (hd : d < 64*poolWords) :
    SCert 6 t (fun v => Piece x s i k v ∧ v.pc = 0x203580 ∧ v.ram = t.ram) := by
  apply SCert.atPc h.pc
  s_step ip20374e with []
  s_jump ip203750 to 0x203757
  s_step ip203757 with [h.dx]
  s_step ip20375a with [h.bp,BitVec.add_assoc,saved.done]
  · exact st.inputs.sub 40 8 (by decide)
  s_step ip20375e with [h.bp,BitVec.add_assoc,saved.ptr]
  · exact st.inputs.sub 56 8 (by decide)
  refine Rules.jcc32 ip203762 0x203580 0x203768 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,blockJns hd,↓reduceIte]
  refine .done ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,saved.toLocals⟩,rfl,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.len
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · first | (simp; done) | simpa using saved.done
  · simpa using h.limit
  · first | (simp; done) | simpa using saved.ptr
  · simpa using h.offset
  · simpa [part] using h.count

theorem publishBlock (safe : Away w K) (h : ReadyBlock x s k d 0x203740 z)
    (saved : SavedCursor x s i k z.ram) (st : Stack s) (hd : d < 64*poolWords)
    (hi : i < 256) (idx : blockIndex x.regs[6] k < 2048) :
    Track w C K 11 z (fun v => Piece x s i k v ∧ v.pc = 0x203580 ∧
      v.ram = publish z.ram i (blockIndex x.regs[6] k) d) := by
  refine (fromStack safe (publishArgs h saved st hd)).bind (k := 7) ?_
  rintro t ⟨ready,ptr,val,ram⟩
  refine (slotStore safe ready ptr val hi idx).bind (k := 6) ?_
  rintro v ⟨after,mem⟩
  rw [ram] at mem
  rw [← mem]
  exact fromStack safe (reloadCopy after (by rw [mem]; exact saved.afterBlock st hi idx _) st hd)

theorem publishNonzero (hd : d < 64*poolWords) (m : Ram) (i idx : Nat) :
    inoBlk (publish m i idx d) i idx ≠ 0 := by
  unfold publish inoBlk
  rw [read_back _ _ _ (by decide) (by decide)]
  intro eq
  have val := blockValue hd
  rw [eq] at val
  change 0 = d+1 at val
  omega

theorem publishState (old : ColdGuardWrite.State w m)
    (hi : i < 256) (ordinary : i ≠ 2) (idx : k < 2048)
    (low : keyPages w ≤ d) (hd : d < 64*poolWords) :
    ColdGuardWrite.State w (publish m i k d) := by
  exact old.block hi ordinary idx _ (by rw [blockValue hd]; omega) (by rw [blockValue hd]; omega)

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
