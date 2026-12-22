import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (strCode strFound)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

variable {src dst : Word} {n : Nat}

theorem loadStringByte (h : ToolsTrace.Cursor strCode origin s 0x11f0)
    (read : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11f5 ∧
      gpr t = setReg (gpr s) 9 ((memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11f5
    (movzx_r32_m8_rex_effect_step_data 0x1000011f0 0x44 (by decide) 1 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000011f0 0x44 (by decide) 1 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem store11f5 (h : Binary.Site strCode s 0x11f5)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x11f9 (gpr s 0 + (gpr s 1 <<< 0) + 0x0) (octet s 9) := by
  refine ToolsTrace.putBlock h 0x11f9 w (octet s 9)
    (mov_m8_r8_rex_effect_step_data 0x1000011f5 0x44 (by decide) 1 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000011f5 0x44 (by decide) 1 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem increase (h : ToolsTrace.Cursor strCode origin s 0x11f9) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11fc ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11fc
    (inc_r64_effect_step 0x1000011f9 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000011f9 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem compareCount (h : ToolsTrace.Cursor strCode origin s 0x11fc) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11ff ∧ gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11ff
    (cmp_r64_r64_effect_step 0x1000011fc 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000011fc 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem again (h : ToolsTrace.Cursor strCode origin s 0x11ff) :
    ∃ t, ToolsTrace.Cursor strCode origin t (if cond s 5 then 0x11f0 else 0x1201) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x11f0 else 0x1201)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000011ff)
      (jcc_rel8_effect_step 0x1000011ff 5 0xef)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000011ff)
      (jcc_rel8_effect_exact 0x1000011ff 5 0xef)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x11f0 else pcAt 0x1201) = _
                          cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem copyStep (h : Binary.Site strCode s 0x11f0) (mem : Loaded s.external)
    (read : Area (gpr s 6 + gpr s 1) 1) (write : Area (gpr s 0 + gpr s 1) 1)
    (low : 0x10000c000 ≤ (gpr s 0 + gpr s 1).toNat) :
    ∃ t, ToolsTrace.LocalPath strCode s t ∧ Binary.Site strCode t
        (if gpr s 2 = gpr s 1 + 1 then 0x1201 else 0x11f0) ∧
      t.external = memStore s.external (gpr s 0 + gpr s 1)
        (memLoad s.external (gpr s 6 + gpr s 1) 8) ∧
      gpr t 1 = gpr s 1 + 1 ∧ ∀ j, j ≠ 1 → j ≠ 9 → gpr t j = gpr s j := by
  obtain ⟨a,pa,ea⟩ := loadStringByte h.tracked (mem.read (by simpa using read))
  obtain ⟨b,store⟩ := store11f5 pa.toSite
    (by rw [ea]; exact (mem.write (by simpa [setReg] using write)).of_external_eq pa.mem)
  have val : octet a 9 = memLoad s.external (gpr s 6 + gpr s 1) 8 := by
    rw [octet,ea]
    simp [setReg]
  have mb := store.mem
  rw [pa.mem,val,ea] at mb
  change b.external = memStore s.external (gpr s 0 + (gpr s 1 <<< 0) + 0)
    (memLoad s.external (gpr s 6 + gpr s 1) 8) at mb
  simp at mb
  have loaded : Loaded b.external := by
    rw [mb]
    exact (change _ _ (n := 8) _ ⟨low,by unfold Area at write; omega⟩).live mem
  have site : Binary.Site strCode b 0x11f9 :=
    ⟨store.ready,store.rip,wide,loaded.code strFound⟩
  obtain ⟨c,pc,ec⟩ := increase site.tracked
  obtain ⟨d,pd,ed,ne⟩ := compareCount pc
  obtain ⟨e,pe,ee⟩ := again pd
  refine ⟨e,(store.path pa).join pe.route,?_,pe.mem.trans mb,?_,?_⟩
  · rw [ne,ec,store.regs,ea] at pe
    simpa [setReg,ite_not] using pe.toSite
  · rw [ee,ed,ec,store.regs,ea]
    rfl
  · intro j h1 h9
    rw [ee,ed,ec,store.regs,ea,setReg,ite_eq_right h1,setReg,ite_eq_right h9]

structure StringInput (s : CPU) (src dst : Word) (bs : Bytes) : Prop where
  mem : Loaded s.external
  data : Resident s.external src bs
  srcArea : Area src bs.length
  dstArea : Area dst bs.length
  low : 0x10000c000 ≤ dst.toNat
  separate : dst.toNat + bs.length ≤ src.toNat ∨ src.toNat + bs.length ≤ dst.toNat
  read : gpr s 6 = src
  write : gpr s 0 = dst
  len : gpr s 2 = BitVec.ofNat 64 bs.length

structure StringCopied (s t : CPU) (dst : Word) (bs : Bytes) : Prop where
  path : ToolsTrace.LocalPath strCode s t
  finish : Binary.Site strCode t 0x1201
  buffer : Resident t.external dst bs
  change : Changed s.external t.external (SpanAt dst bs.length)
  keep : ∀ j, j ≠ 1 → j ≠ 9 → gpr t j = gpr s j

private theorem advanceCopy {i : Nat} (h : StringInput s src dst bs)
    (pos : Binary.Site strCode s 0x11f0) (index : gpr s 1 = BitVec.ofNat 64 i)
    (lt : i < bs.length) (done : Resident s.external dst (bs.take i)) :
    ∃ t, ToolsTrace.LocalPath strCode s t ∧ Binary.Site strCode t (if i+1 = bs.length then 0x1201 else 0x11f0) ∧
      StringInput t src dst bs ∧ gpr t 1 = BitVec.ofNat 64 (i+1) ∧
      Resident t.external dst (bs.take (i+1)) ∧ Changed s.external t.external (SpanAt dst bs.length) ∧
      ∀ j, j ≠ 1 → j ≠ 9 → gpr t j = gpr s j := by
  have areas := h.srcArea
  have aread := h.dstArea
  unfold Area at areas aread
  have low := h.low
  have sep := h.separate
  have fromSrc := bump_nat src i (by omega)
  have toDst := bump_nat dst i (by omega)
  have input : gpr s 6 + gpr s 1 = bump src i := by rw [h.read,index]; rfl
  have output : gpr s 0 + gpr s 1 = bump dst i := by rw [h.write,index]; rfl
  obtain ⟨t,walk,next,mem,count,keep⟩ := copyStep pos h.mem
    (by rw [input]; unfold Area; omega) (by rw [output]; unfold Area; omega)
    (by rw [output]; omega)
  rw [input,output,byte_load (h.data i lt)] at mem
  have step : gpr s 1 + 1 = BitVec.ofNat 64 (i+1) := by rw [index,BitVec.ofNat_add]; rfl
  have last : gpr s 2 = gpr s 1 + 1 ↔ i+1 = bs.length := by
    rw [h.len,step]
    constructor
    · intro eq
      have nat := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at nat
      omega
    · intro eq; rw [eq]
  simp only [last] at next
  have ch : Changed s.external t.external (SpanAt (bump dst i) 1) := by
    rw [mem]
    exact change _ _ _ ⟨by omega,by omega⟩
  have bytes := ch.bytes h.data (by omega) (by unfold SpanAt; intros; omega)
  have len : (bs.take i).length = i := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have snoc := h.mem.snoc (b := bs[i]) done (by unfold Area; omega) low
  rw [len] at snoc
  refine ⟨t,walk,next,⟨ch.live h.mem,bytes,h.srcArea,h.dstArea,low,sep,?_,?_,?_⟩,count.trans step,
    ?_,ch.widen (by unfold SpanAt; intros; omega),keep⟩
  · exact (keep 6 (by decide) (by decide)).trans h.read
  · exact (keep 0 (by decide) (by decide)).trans h.write
  · exact (keep 2 (by decide) (by decide)).trans h.len
  · rw [mem,List.take_succ_eq_append_getElem lt]; exact snoc

private theorem loop (n : Nat) {i : Nat} (left : bs.length = i+n+1)
    (h : StringInput s src dst bs) (pos : Binary.Site strCode s 0x11f0)
    (index : gpr s 1 = BitVec.ofNat 64 i) (done : Resident s.external dst (bs.take i)) :
    ∃ t, StringCopied s t dst bs := by
  induction n generalizing s i with
  | zero =>
    obtain ⟨t,walk,out,_,_,data,ch,keep⟩ := advanceCopy h pos index (by omega) done
    rw [ite_eq_left (by omega)] at out
    rw [List.take_of_length_le (by omega)] at data
    exact ⟨t,walk,out,data,ch,keep⟩
  | succ n ih =>
    obtain ⟨t,walk,out,next,count,data,ch,keep⟩ := advanceCopy h pos index (by omega) done
    rw [ite_eq_right (by omega)] at out
    obtain ⟨u,after⟩ := ih (i := i+1) (by omega) next out count data
    exact ⟨u,walk.join after.path,after.finish,after.buffer,ch.trans after.change,
      fun j p q => (after.keep j p q).trans (keep j p q)⟩

theorem StringInput.copy (h : StringInput s src dst bs) (pos : Binary.Site strCode s 0x11f0)
    (start : gpr s 1 = 0) (positive : 0 < bs.length) :
    ∃ t, StringCopied s t dst bs :=
  loop (bs.length-1) (i := 0) (by omega) h pos start Resident.nil

end JobChannel.HTTPS.Agent.ProcessResults
