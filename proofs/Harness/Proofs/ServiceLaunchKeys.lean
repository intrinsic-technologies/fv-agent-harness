import Harness.Proofs.ServiceLaunchWipes
import Harness.Proofs.ServiceLaunchTest
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

variable [DataModel σ] [StackModel σ] {file : ByteArray} {i : Nat}

structure FileBytes (s : X86.State σ) (file : ByteArray) : Prop where
  read : ∀ i, i < file.size → DataReadable s (bump keyAddr i) 1
  value : Contains s.external keyAddr file.size (baByte file)

omit [StackModel σ] in
theorem FileBytes.same (src : FileBytes s file) (eq : t.external = s.external) : FileBytes t file :=
  ⟨fun i hi => (src.read i hi).of_external_eq eq, by rw [eq]; exact src.value⟩

theorem validateByte (h : StartupCursor origin s 0x19b6)
    (src : FileBytes s file) (dst : gpr s 2 = dstAddr) (bound : file.size ≤ 1024)
    (idx : gpr s 8 = BitVec.ofNat 64 i) (lt : i < file.size)
    (len : gpr s 0 = BitVec.ofNat 64 file.size)
    (lastIdx : gpr s 1 = BitVec.ofNat 64 (file.size-1))
    (table : gpr s 6 = 0x4000000000003)
    (flag : octet s 7 = marker (!(keyFlag file i))) :
    ∃ t, KeyStep origin s t file.size (i+1) (keyFlag file (i+1)) := by
  have addr : gpr s 2 + (gpr s 8 <<< 0) + 0xc = bump keyAddr i := by
    rw [dst,idx,keyAddr,← bump_add]; exact indexed _ _ 12
  obtain ⟨a,ha,ga⟩ := at19b6 h (by rw [addr]; exact src.read _ lt)
  rw [addr,byteLoad _ (src.value i lt)] at ga
  have value : octet a 9 = (baByte file i).toBitVec := by
    simp +decide only [octet,ga,setReg,↓reduceIte,narrow]
  obtain ⟨b,hb,kb⟩ := tokenPath ha value (by rw [ga]; exact table)
  have keep : Keep s b [9,10] := by
    intro j hj
    rw [kb j hj,ga,setReg,ite_eq_right (by simp at hj; exact hj.1)]
  have ix := (keep 8 (by decide)).trans idx
  have one : ∃ t, KeyStep origin b t file.size (i+1) (keyFlag file (i+1)) := by
    rw [keyFlag,check]
    cases ok : tokenTest (baByte file i) with
    | true =>
      rw [ok] at hb
      exact acceptByte hb ix lt bound ((keep 0 (by decide)).trans len)
        (by rw [octet,keep 7 (by decide)]; exact flag)
    | false =>
      rw [ok] at hb
      exact rejectByte hb ix lt bound ((keep 1 (by decide)).trans lastIdx)
  obtain ⟨t,out⟩ := one
  refine ⟨t,out.route,?_,out.index,out.flag⟩
  intro j hj
  rw [out.keep j hj,keep j (by simp at hj ⊢; exact hj.2.2)]

theorem keyLoop (h : StartupCursor origin s 0x19b6)
    (src : FileBytes s file) (dst : gpr s 2 = dstAddr)
    (bound : 1 ≤ file.size ∧ file.size ≤ 1024)
    (len : gpr s 0 = BitVec.ofNat 64 file.size)
    (lastIdx : gpr s 1 = BitVec.ofNat 64 (file.size-1))
    (table : gpr s 6 = 0x4000000000003) (idx : gpr s 8 = 0) (flag : octet s 7 = 0) :
    ∀ i, i ≤ file.size → ∃ t, KeyStep origin s t file.size i (keyFlag file i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨s,by rw [keyPc,ite_eq_right (by omega)]; exact h,fun _ _ => rfl,
      fun _ => idx,fun _ => flag⟩
  | succ i ih =>
    intro lt
    obtain ⟨a,inv⟩ := ih (by omega)
    have pos := inv.route
    rw [keyPc,ite_eq_right (Nat.ne_of_lt lt)] at pos
    obtain ⟨t,out⟩ := validateByte pos (src.same (pos.mem.trans h.mem.symm))
      ((inv.keep 2 (by decide)).trans dst) bound.2 (inv.index lt) lt
      ((inv.keep 0 (by decide)).trans len) ((inv.keep 1 (by decide)).trans lastIdx)
      ((inv.keep 6 (by decide)).trans table) (inv.flag lt)
    exact ⟨t,out.route,fun j hj => (out.keep j hj).trans (inv.keep j hj),out.index,out.flag⟩

theorem validateFile (h : StartupCursor origin s 0x19a0)
    (src : FileBytes s file) (dst : gpr s 2 = dstAddr)
    (bound : 1 ≤ file.size ∧ file.size ≤ 1024) (len : gpr s 0 = BitVec.ofNat 64 file.size) :
    ∃ t, StartupCursor origin t (if Page.validToken file then 0x1a1d else 0x1a08) ∧
      Keep s t [1,6,7,8,9,10] := by
  obtain ⟨a,ha,ga⟩ := at19a0 h
  obtain ⟨b,hb,gb⟩ := at19a4 ha
  obtain ⟨c,hc,gc⟩ := at19a7 hb
  obtain ⟨d,hd,gd⟩ := at19b1 hc
  obtain ⟨e,he,ge⟩ := at19b3 hd
  have keep : Keep s e [1,6,7,8,9,10] := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [ge,gd,gc,gb,ga]
    simp only [setReg,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2.1,ite_false]
  have last : gpr e 1 = BitVec.ofNat 64 (file.size-1) := by
    rw [ge,gd,gc,gb,ga]
    change gpr s 0 + (-1#64) = _
    rw [len,← BitVec.sub_eq_add_neg]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  obtain ⟨t,out⟩ := keyLoop he (src.same (he.mem.trans h.mem.symm))
    ((keep 2 (by decide)).trans dst) bound ((keep 0 (by decide)).trans len) last
    (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc,gb,BitVec.xor_self]; rfl)
    (by rw [octet,ge,gd,BitVec.xor_self]; rfl) file.size (Nat.le_refl _)
  have pos := out.route
  rw [keyPc,ite_eq_left rfl,keyFlag_eq] at pos
  rw [Page.validToken,decide_eq_true bound,Bool.true_and]
  refine ⟨t,pos,?_⟩
  intro j hj
  rw [out.keep j (by simp at hj ⊢; exact hj.2.2),keep j hj]

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
