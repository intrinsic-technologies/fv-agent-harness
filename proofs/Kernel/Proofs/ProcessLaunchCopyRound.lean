import Kernel.Proofs.ProcRecoveryLoadCopyLoop

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Elf (baByte)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {s src info done len va off filesz size d ret start count : Addr} {n : Nat}
  {x y z : View} {w : InitialWorld} {D : Addr → Prop} {j : Nat} {m t q u : Ram}
  {r : RoleLoader.Role}

def Others (i : Fin 16) (d : Addr) (n : Nat) (p : Addr) : Prop :=
  data i p ∧ ¬ Window d.toNat n p

theorem othersFrame (h : Caller i s src info x) (fr : Frame (offLookup s) m t)
    (mem : q = pushed s ret t) (dst : Frame (HighCopy.outside (s-128) d n) q u) :
    Frame (Others i d n) m u := by
  have initial : Frame (offLookup s) m q := by rw [mem]; exact fr.trans (h.scratchFrame _ _)
  have below : (s-128).toNat = s.toNat-128 := h.below 128 (by decide)
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  refine (initial.mono ?_).trans (dst.mono ?_)
  · rintro p ⟨dp,_⟩
    unfold data Window at dp
    unfold offLookup Window
    omega
  · rintro p ⟨dp,nw⟩
    refine ⟨nw,?_⟩
    unfold data Window at dp
    unfold Window
    omega

theorem fillExact (hw : valid w) (h : Caller i s src info x) (a : Clipped i s done len va filesz y z)
    (zero : filesz.toNat ≤ done.toNat)
    (dst : Destination i (physical i (done+va)) (copyCount va len filesz done).toNat)
    (back : UserRun.SlotBacked y.ram i) :
    let n := copyCount va len filesz done
    HighCert.PublicTrack w D (journal i) (fillCost n) z
      (fun r => (Progress i s (done+n) y r ∧ Bytes r.ram (physical i (done+va)).toNat n.toNat
        (fun _ => 0)) ∧ Frame (Others i (physical i (done+va)) n.toNat) y.ram r.ram) := by
  dsimp only [fillCost]
  refine (HighCert.PublicTrack.ofDirect (fillCall h a zero (a.fillBytes zero) dst back)).bind
    fun t c => ?_
  refine (HighCert.PublicTrack.memset c.call (dst.offKey hw) (D := D) (J := journal i)
    (fun k hk => dst.log k hk _)).bind fun u post => ?_
  refine HighCert.PublicTrack.ofDirect ((fillReturn c post).weaken ?_)
  rintro r ⟨head,mem⟩
  refine ⟨⟨⟨head,?_⟩,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    have zeroByte : Fill.value t = 0 := by rw [Fill.value,c.zero]; rfl
    simpa only [zeroByte] using post.filled
  · rw [mem]
    exact othersFrame h a.frame c.mem post.frame

theorem copyModuleExact (hw : valid w) (h : Caller i s src info x)
    (a : Fragment i s done d start count 0x20648d y z)
    (source : memLoad y.ram (s-56) 64 = src) (im : Source.Module w r src y.ram)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i) :
    HighCert.PublicTrack w D (journal i) (memcpyCost count) z
      (fun v => (Progress i s (done+count) y v ∧ FileBytes v.ram d (r.bytes w)
        start.toNat count.toNat) ∧ Frame (Others i d count.toNat) y.ram v.ram) := by
  unfold memcpyCost
  refine (HighCert.PublicTrack.ofDirect (copyCall h a source im fit)).bind fun t c => ?_
  have frame : Frame (offLookup s) y.ram t.ram := by
    rw [c.mem]
    exact a.frame.trans (h.scratchFrame _ _)
  have image := h.scratchImage frame im.image
  have call := c.caller image fit dst (h.scratchBack frame back)
  have lim := moduleLimit image fit
  refine (HighCert.PublicTrack.memcpy (D := D) (J := journal i) call
    (.low hw (by omega)) (dst.offKey hw) (HighCopy.module_stable lim)
    (HighCopy.high_stable dst.high) (fun k hk v _ => dst.log k hk v)).bind fun u post => ?_
  refine HighCert.PublicTrack.ofDirect ((copyReturn c post).weaken ?_)
  rintro v ⟨head,mem⟩
  refine ⟨⟨⟨head,?_⟩,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    exact moduleBytes image fit post.copied
  · rw [mem]
    exact othersFrame h a.frame c.mem post.frame

theorem readFileExact (hw : valid w) (h : Caller i s src info x)
    (a : Clipped i s done len va filesz y z)
    (im : Source.Module w r src y.ram) (srcWord : memLoad y.ram (s-56) 64 = src)
    (pos : memLoad y.ram (s-88) 64 = off) (early : done.toNat < filesz.toNat)
    (c : CopyStep va len off filesz (elfSrcSize y.ram src) done (copyCount va len filesz done))
    (back : UserRun.SlotBacked y.ram i) :
    let n := copyCount va len filesz done
    HighCert.PublicTrack w D (journal i) (fileCost n) z
      (fun v => (Progress i s (done+n) y v ∧ FileBytes v.ram (physical i (done+va)) (r.bytes w)
        (done+off).toNat n.toNat) ∧ Frame (Others i (physical i (done+va)) n.toNat) y.ram v.ram) := by
  have fit := fileSize c early
  dsimp only [fileCost]
  refine (HighCert.PublicTrack.ofDirect (selectFile a early c)).bind fun _ b => ?_
  refine (HighCert.PublicTrack.ofDirect (rangeCheck h b pos srcWord fit)).bind fun _ f => ?_
  refine (HighCert.PublicTrack.ofDirect (moduleBranch f im.kind)).bind fun _ g => ?_
  rw [im.size] at fit
  exact copyModuleExact hw h g srcWord im fit (target i c) back

structure RoundBytes (i : Fin 16) (b : ByteArray) (va off filesz done count : Addr)
    (y z : Ram) : Prop where
  written : ∀ v : Addr, Small v → (done+va).toNat ≤ v.toNat →
    v.toNat < (done+va).toNat + count.toNat →
    peek z (physical i v) = some (if v.toNat - va.toNat < filesz.toNat
      then baByte b (off.toNat + (v.toNat - va.toNat)) else 0)
  others : ∀ v : Addr, 0x100000000 ≤ v.toNat → v.toNat < 0x102000000 →
    ¬ ((done+va).toNat ≤ v.toNat ∧ v.toNat < (done+va).toNat + count.toNat) →
    peek z (physical i v) = peek y (physical i v)

theorem physical_offset (i : Fin 16) {a v : Addr} (_sa : Small a) (_sv : Small v)
    (le : a.toNat ≤ v.toNat) :
    physical i a + BitVec.ofNat 64 (v.toNat - a.toNat) = physical i v := by
  have e : BitVec.ofNat 64 (v.toNat - a.toNat) = v - a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.isLt)
  rw [e]
  unfold physical
  rw [BitVec.add_assoc,BitVec.sub_add_comm,BitVec.add_comm a (v - a),BitVec.sub_add_cancel]

theorem Others.user {c : CopyStep va len off filesz size done count}
    (fr : Frame (Others i (physical i (done+va)) count.toNat) m t) (v : Addr)
    (lo : 0x100000000 ≤ v.toNat) (hi : v.toNat < 0x102000000)
    (out : ¬ ((done+va).toNat ≤ v.toNat ∧ v.toNat < (done+va).toNat + count.toNat)) :
    peek t (physical i v) = peek m (physical i v) := by
  have sm : Small v := ⟨lo,by omega⟩
  have dlo : 0x100000000 ≤ (done+va).toNat := c.lower
  have dhi : (done+va).toNat+count.toNat ≤ 0x102000000 := c.upper
  have sd : Small (done+va) := ⟨dlo,by omega⟩
  have pv := physical_nat i sm
  have pd := physical_nat i sd
  refine fr _ ⟨?_,?_⟩
  · unfold data Window
    omega
  · unfold Window
    omega

theorem copyRoundExact (hw : valid w) (h : Caller i s src info x)
    (a : CopyHead i s done y) (p : Prepared w r i s src j m y.ram)
    (more : done.toNat < (phMemsz m (phAt j)).toNat) :
    let va := phVa m (phAt j)
    let len := phMemsz m (phAt j)
    let filesz := phFilesz m (phAt j)
    HighCert.PublicTrack w D (journal i) (fragmentCost va len filesz done) y
      (fun z => Progress i s (done + copyCount va len filesz done) y z ∧
        RoundBytes i (r.bytes w) va (phOff m (phAt j)) filesz done
          (copyCount va len filesz done) y.ram z.ram) := by
  obtain ⟨small,mapped⟩ := p.mapped done more
  have c := copy_step p.valid more
  dsimp only [fragmentCost]
  refine (HighCert.PublicTrack.ofDirect
    (lookup h a more p.fields.len p.fields.va p.space small mapped)).bind fun _ b => ?_
  refine (HighCert.PublicTrack.ofDirect (clip h b small p.fields.file)).bind fun _ f => ?_
  have dlo : 0x100000000 ≤ (done + phVa m (phAt j)).toNat := c.lower
  have dhi : (done + phVa m (phAt j)).toNat + (copyCount (phVa m (phAt j)) (phMemsz m (phAt j))
      (phFilesz m (phAt j)) done).toNat ≤ 0x102000000 := c.upper
  have sd : Small (done + phVa m (phAt j)) := ⟨dlo,by omega⟩
  have pd := physical_nat i sd
  have cur := c.current
  split
  · rename_i zero
    refine (fillExact hw h f zero (target i c) p.space.backed).weaken fun z res => ?_
    obtain ⟨⟨prog,bytes⟩,fr⟩ := res
    refine ⟨prog,⟨?_,fun v lo hi out => Others.user (c := c) fr v lo hi out⟩⟩
    intro v sm lo hi
    have pv := physical_nat i sm
    have k := bytes (v.toNat - (done + phVa m (phAt j)).toNat) (by omega)
    have eq : BitVec.ofNat 64 ((physical i (done + phVa m (phAt j))).toNat +
        (v.toNat - (done + phVa m (phAt j)).toNat)) = physical i v := by
      rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      exact physical_offset i sd sm lo
    rw [eq] at k
    rw [k,ite_eq_right (by omega)]
  · rename_i early
    have early' : done.toNat < (phFilesz m (phAt j)).toNat := Nat.lt_of_not_ge early
    obtain ⟨offEq,fitF,_⟩ := c.file early'
    refine (readFileExact hw h f p.module p.source p.fields.off early' c p.space.backed).weaken
      fun z res => ?_
    obtain ⟨⟨prog,bytes⟩,fr⟩ := res
    refine ⟨prog,⟨?_,fun v lo hi out => Others.user (c := c) fr v lo hi out⟩⟩
    intro v sm lo hi
    have pv := physical_nat i sm
    have next := c.next
    have k := bytes (v.toNat - (done + phVa m (phAt j)).toNat) (by omega)
    have eq : physical i (done + phVa m (phAt j)) +
        BitVec.ofNat 64 (v.toNat - (done + phVa m (phAt j)).toNat) = physical i v :=
      physical_offset i sd sm lo
    rw [eq] at k
    refine k.trans ?_
    rw [ite_eq_left (by omega)]
    try dsimp only
    congr 2
    omega

end Kernel.Proofs.Direct.ProcRecovery.Load
