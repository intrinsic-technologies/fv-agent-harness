import Harness.Proofs.ServiceDecodeRememberInsert
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}
structure RememberScanning (s t : X86.State σ) (pc i k : Nat) : Prop extends Callee s t pc Nowhere where
  value : dword t 3 = BitVec.ofNat 32 i
  zero : dword t 14 = 0
  ptr : gpr t 13 = cell i 12
  index : gpr t 12 = BitVec.ofNat 64 k
  slot : gpr t 15 = idSlot k

variable [Separate σ] [StackModel σ]

theorem scanCompare (p : RememberScanning s t 0x466f i k)
    (h : Seen s.external seen) (hk : k < seen.length) (str : StringRow s.external i bs) :
    ∃ u, RememberScanning s u 0x4697 i k ∧ (dword u 0 = 0 ↔ bs = seen[k]) := by
  have small := str.small
  have := h.bound
  have ptr : gpr t 13 + 0 = cell i 12 := by
    rw [p.ptr,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨l,hl,field,left⟩ := (p.string str).source
  obtain ⟨a,ha,ga⟩ := x466f (p.site rememberFound).start
    (p.loaded.read (ptr.symm ▸ cell_area small (by decide)))
  rw [ptr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4673 ha
  obtain ⟨c,hc,gc⟩ := x467a hb
  have src : gpr b 7 + gpr b 2 = bump decoded l := by rw [BitVec.add_comm,gb,ga]; rfl
  rw [src] at gc
  have pc := p.toCallee.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have addr : gpr c 15 + 0 = idSlot k := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gc,gb,ga]; exact p.slot
  obtain ⟨j,slot,other⟩ := (pc.names h).row k hk
  have small' := other.small
  obtain ⟨d,hd,gd⟩ := x467d (pc.site rememberFound).start
    (pc.loaded.read (addr.symm ▸ idSlot_area (by omega)))
  rw [addr,show memLoad _ _ 32 = _ from slot,u32_widen (by omega)] at gd
  have val : gpr d 0 = BitVec.ofNat 64 j := by rw [gd]; rfl
  obtain ⟨e,he,ge⟩ := x4680 hd
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  obtain ⟨f,hf,gf⟩ := x4684 he
  have pf := pc.later hf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have ea : gpr f 1 + (gpr f 0 <<< (2 : Nat)) + 0xc = cell j 12 := by rw [gf,ge]; rfl
  obtain ⟨g,hg,gg⟩ := x468b (pf.site rememberFound).start (pf.loaded.read (ea.symm ▸ cell_area small' (by decide)))
  obtain ⟨v,hv,loc,right⟩ := other.source
  rw [ea,hf.mem,show memLoad _ _ 32 = _ from loc,u32_widen (by omega)] at gg
  obtain ⟨r,hr,gr⟩ := x468f hg
  have src' : gpr g 6 + gpr g 2 = bump decoded v := by
    rw [BitVec.add_comm,gg,gf,ge,gd,gc,gb]; rfl
  rw [src'] at gr
  have pr := pf.later hr (by rw [gr,gg]; rfl) (by rw [gr,gg]; rfl)
  obtain ⟨y,w⟩ := x4692 (pr.site rememberFound) pr.pushRoom
  obtain ⟨u,pu,_,eq,keep⟩ := pr.strcmp (xs := bs) (ys := seen[k]) w
    (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [hr.mem,hf.mem,hc.mem,gr,gg,gf,ge,gd,gc]; exact left)
    (by rw [hr.mem,hf.mem,gr]; exact right)
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,eq⟩
  · rw [dword,keep 3 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.value
  · rw [dword,keep 14 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.zero
  · rw [keep 13 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.ptr
  · rw [keep 12 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.index
  · rw [keep 15 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.slot

omit [Separate σ] [StackModel σ] [Bindings] in
theorem nextSlot : idSlot k + 4 = idSlot (k+1) := by
  rw [idSlot,idSlot,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,BitVec.add_zero,
    BitVec.add_assoc,BitVec.ofNat_add,BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_mul]
  rfl

theorem scanNext (p : RememberScanning s t 0x469b i k) (h : Seen s.external seen) (hk : k < seen.length) :
    (if k+1 < seen.length then ∃ u, RememberScanning s u 0x466f i (k+1)
    else ∃ u, Callee s u 0x46b1 Nowhere ∧ dword u 3 = BitVec.ofNat 32 i ∧
      gpr u 0 = BitVec.ofNat 64 seen.length) := by
  have := h.bound
  obtain ⟨a,ha,ga⟩ := x469b (p.site rememberFound).start
  rw [p.index,rowStep] at ga
  have pa := p.toCallee.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x469e (pa.site rememberFound).start
    (pa.loaded.read (.inr (.inr (.inl (by decide)))))
  have count : memLoad a.external 0x1008a7744 32 = _ := (pa.names h).count
  rw [count,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := x46a4 hb
  have slot : gpr b 15 = idSlot k := by rw [gb,ga]; exact p.slot
  rw [slot,nextSlot] at gc
  obtain ⟨d,hd,gd,fd⟩ := x46a8 hc
  obtain ⟨e,he,ge⟩ := x46ab hd
  have idx : gpr c 12 = BitVec.ofNat 64 (k+1) := by rw [gc,gb,ga]; rfl
  have n : gpr c 0 = BitVec.ofNat 64 seen.length := by rw [gc,gb]; rfl
  rw [fd,idx,n,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at he
  split
  · next lt =>
    rw [decide_eq_true lt] at he
    have pe := pa.later he (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
    refine ⟨e,pe,?_,?_,?_,?_,?_⟩
    · rw [dword,ge,gd,gc,gb,ga]; exact p.value
    · rw [dword,ge,gd,gc,gb,ga]; exact p.zero
    · rw [ge,gd,gc,gb,ga]; exact p.ptr
    · rw [ge,gd,idx]
    · rw [ge,gd,gc]; rfl
  · next geq =>
    rw [decide_eq_false geq] at he
    obtain ⟨u,hu,gu⟩ := x46ad he
    have pu := pa.later hu (by rw [gu,ge,gd,gc,gb]; rfl) (by rw [gu,ge,gd,gc,gb]; rfl)
    exact ⟨u,pu,by rw [dword,gu,ge,gd,gc,gb,ga]; exact p.value,by rw [gu,ge,gd,n]⟩

theorem scanLoop {t : X86.State σ} {k : Nat} (p : RememberScanning s t 0x466f i k)
    (h : Seen s.external seen) (space : seen.length < 137)
    (hk : k < seen.length) (str : StringRow s.external i bs) :
    (if bs ∈ seen.drop k then ∃ u, RememberDone s u seen seen 0
    else ∃ u, RememberDone s u seen (seen ++ [bs]) 1) := by
  obtain ⟨a,pa,eq⟩ := scanCompare p h hk str
  obtain ⟨b,hb,gb,fb⟩ := x4697 (pa.site rememberFound).start
  obtain ⟨c,hc,gc⟩ := x4699 hb
  rw [fb] at hc
  have pc := pa.toCallee.later hc (by rw [gc,gb]) (by rw [gc,gb])
  have zero : dword c 14 = 0 := by rw [dword,gc,gb]; exact pa.zero
  rw [List.drop_eq_getElem_cons hk]
  by_cases hit : bs = seen[k]
  · rw [ite_eq_left (List.mem_cons.mpr (.inl hit))]
    rw [eq.mpr hit,beq_self_eq_true] at pc
    exact rememberSame pc h zero (by decide)
  rw [beq_eq_false_iff_ne.mpr (fun w => hit (eq.mp w))] at pc
  have q : RememberScanning s c 0x469b i k := ⟨pc,by rw [dword,gc,gb]; exact pa.value,zero,
    by rw [gc,gb]; exact pa.ptr,by rw [gc,gb]; exact pa.index,by rw [gc,gb]; exact pa.slot⟩
  have more := scanNext q h hk
  simp only [List.mem_cons,hit,false_or]
  split at more
  · next lt =>
    obtain ⟨u,pu⟩ := more
    exact scanLoop pu h space lt str
  · next stop =>
    obtain ⟨u,pu,idx,count⟩ := more
    rw [List.drop_eq_nil_of_le (by omega),ite_eq_right (by simp)]
    exact rememberInsert pu h space str idx count
termination_by seen.length-k

end JobChannel.HTTPS.Agent.ServiceElf.Decode
