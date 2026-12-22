import Harness.Proofs.ServiceDecodeHistoryGuard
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

section
omit [Bindings]
theorem u32_nat {n : Nat} (small : n < 2^32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem u32_widen {n : Nat} (small : n < 2^32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,u32_nat small,BitVec.toNat_ofNat]

theorem u32_narrow {n : Nat} :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

end

structure Row (s t : X86.State σ) (pc : Nat) (bs : Bytes) (a i : Nat) : Prop
    extends AtHistory s t pc bs where
  initial : dword t 12 = BitVec.ofNat 32 (a+1)
  base : gpr t 13 = values
  index : dword t 0 = BitVec.ofNat 32 i

def LoopHead (s : X86.State σ) (bs : Bytes) (a i stop : Nat) :=
  if i < stop then ∃ t, Row s t 0x403d bs a i else ∃ t, AtHistory s t 0x4089 bs

variable [Separate σ]

theorem historyIndex (p : AtHistory s t 0x401e []) (data : Retained s.external raw a stop chunks) :
    LoopHead s [] a (a+1) stop := by
  have := data.lower
  have := data.upper
  have small : a ≤ 65536 := by omega
  obtain ⟨b,hb,gb⟩ := x401e p.toSite.start (p.loaded.read stored_area.2.1)
  have root : memLoad t.external 0x100de7770 32 = _ := p.field (by decide) data.root
  rw [root,u32_widen (by omega)] at gb
  have val : gpr b 0 = BitVec.ofNat 64 a := by rw [gb]; rfl
  obtain ⟨c,hc,gc⟩ := x4024 hb
  rw [val,show BitVec.ofNat 64 a + 0x1 = BitVec.ofNat 64 (a+1) from
    (BitVec.ofNat_add a 1).symm,u32_narrow,u32_widen (by omega)] at gc
  have keep : gpr c 0 = BitVec.ofNat 64 a := by rw [gc]; exact val
  obtain ⟨d,hd,gd⟩ := x4028 hc
  rw [keep,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  obtain ⟨e,he,ge⟩ := x402c hd
  have pe := p.later he (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
  have init : dword e 12 = BitVec.ofNat 32 (a+1) := by
    rw [dword,ge,gd,gc]
    exact u32_narrow
  have addr : gpr e 13 + (gpr e 0 <<< (2 : Nat)) + 4 = cell a 4 := by rw [ge,gd]; rfl
  obtain ⟨f,hf,gf,ff⟩ := x4033 pe.toSite.start (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨g,hg,gg⟩ := x4038 hf
  rw [ff,init,addr,pe.cell small (by decide) data.table,u32_nat (by omega),u32_nat (by omega)] at hg
  unfold LoopHead
  split
  · next lt =>
    rw [decide_eq_true lt] at hg
    obtain ⟨v,hv,gv⟩ := x403a hg
    have before : dword g 12 = BitVec.ofNat 32 (a+1) := by rw [dword,gg,gf]; exact init
    rw [before,u32_widen (by omega)] at gv
    refine ⟨v,pe.later hv (by rw [gv,gg,gf]; rfl) (by rw [gv,gg,gf]; rfl),?_,?_,?_⟩
    · rw [dword,gv]; exact before
    · rw [gv,gg,gf,ge]; rfl
    · rw [dword,gv]; exact u32_narrow
  · next geq =>
    rw [decide_eq_false geq] at hg
    exact ⟨g,pe.later hg (by rw [gg,gf]) (by rw [gg,gf])⟩

theorem historyNext (p : AtHistory s t 0x4073 bs)
    (data : Retained s.external raw a stop chunks) (small : i ≤ 65536)
    (init : dword t 12 = BitVec.ofNat 32 (a+1))
    (base : gpr t 13 = values) (idx : gpr t 14 = rowIndex i)
    (next : field32 s.external (cell i 4) j) (lim : j ≤ stop) :
    LoopHead s bs a j stop := by
  have := data.lower
  have := data.upper
  have rootSmall : a ≤ 65536 := by omega
  have addr : gpr t 13 + (gpr t 14 <<< (2 : Nat)) + 4 = cell i 4 := by rw [base,idx]; rfl
  obtain ⟨b,hb,gb⟩ := x4073 p.toSite.start (p.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,p.cell small (by decide) next,u32_widen (by omega)] at gb
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,hc,gc⟩ := x4078 pb.toSite.start (pb.loaded.read stored_area.2.1)
  have root : memLoad b.external 0x100de7770 32 = _ := pb.field (by decide) data.root
  rw [root,u32_widen (by omega)] at gc
  have val : gpr c 1 = BitVec.ofNat 64 a := by rw [gc]; rfl
  obtain ⟨d,hd,gd⟩ := x407e hc
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  have pd := pb.later hd (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
  have ea : gpr d 13 + (gpr d 1 <<< (2 : Nat)) + 4 = cell a 4 := by
    have ag : gpr d 13 = values := by rw [gd,gc,gb]; exact base
    rw [ag,gd]; rfl
  have num : dword d 0 = BitVec.ofNat 32 j := by rw [dword,gd,gc,gb]; exact u32_narrow
  obtain ⟨e,he,ge,fe⟩ := x4082 pd.toSite.start (pd.loaded.read (ea.symm ▸ cell_area rootSmall (by decide)))
  obtain ⟨f,hf,gf⟩ := x4087 he
  rw [fe,num,ea,pd.cell rootSmall (by decide) data.table,u32_nat (by omega),u32_nat (by omega)] at hf
  unfold LoopHead
  split
  · next lt =>
    rw [decide_eq_true lt] at hf
    refine ⟨f,pd.later hf (by rw [gf,ge]) (by rw [gf,ge]),?_,?_,?_⟩
    · rw [dword,gf,ge,gd,gc,gb]; exact init
    · rw [gf,ge,gd,gc,gb]; exact base
    · rw [dword,gf,ge]; exact num
  · next geq =>
    rw [decide_eq_false geq] at hf
    exact ⟨f,pd.later hf (by rw [gf,ge]) (by rw [gf,ge])⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
