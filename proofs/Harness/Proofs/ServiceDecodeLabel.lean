import Harness.Proofs.ServiceDecodeLabelLength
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

variable [Separate σ] [StackModel σ]

def labelValue (o : Option Bytes) (cap : Nat) (allowEmpty : BitVec 32) : Word :=
  match o with
  | none => 0
  | some bs =>
    if allowEmpty ≠ 0 ∨ bs ≠ [] then
      if bs.length ≤ cap then 1 else 0
    else 0

theorem labelString (p : LabelAt s t 0x46fb)
    (str : StringRow s.external i bs) (idx : gpr t 1 = rowIndex i) (base : gpr t 6 = values)
    (cap : dword t 3 = dword s 6) (flag : dword t 2 = dword s 2) (zero : gpr t 0 = 0) :
    ∃ u, LabelDone s u (labelValue (some bs) (dword s 6).toNat (dword s 2)) := by
  have ea : gpr t 6 + (gpr t 1 <<< (2 : Nat)) + 12 = cell i 12 := by rw [base,idx]; rfl
  have := p.args.room.1
  obtain ⟨l,hl,field,text⟩ := (str.transport p.delta (by unfold Spills; intros; omega)).source
  obtain ⟨a,ha,ga⟩ := x46fb p.toSite.start (p.loaded.read (ea.symm ▸ cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x46ff ha
  obtain ⟨c,hc,gc,fc⟩ := x4706 hb
  obtain ⟨d,hd,gd⟩ := x4708 hc
  have edx : dword b 2 = dword s 2 := by rw [dword,gb,ga]; exact flag
  rw [fc,edx] at hd
  have pd := p.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have ebx : dword d 3 = dword s 6 := by rw [dword,gd,gc,gb,ga]; exact cap
  have src : gpr d 7 + gpr d 1 = bump decoded l := by rw [gd,gc,gb,ga]; rfl
  simp only [labelValue]
  by_cases allow : dword s 2 = 0
  · rw [allow,beq_self_eq_true] at pd
    have := text.lo
    have := text.hi
    have loc : gpr d 1 + (gpr d 7 <<< (0 : Nat)) + 0 = bump decoded l := by
      rw [BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,BitVec.add_comm,src]
    obtain ⟨e,he,ge,fe⟩ := x470a pd.toSite.start
      (by rw [loc]; exact pd.loaded.read (.inr (.inr (.inl (by omega)))))
    obtain ⟨f,hf,gf⟩ := x470e he
    rw [fe,loc,hd.mem] at hf
    have pf := pd.later hf (by rw [gf,ge]) (by rw [gf,ge])
      (by rw [gf,ge]) (by rw [gf,ge]) (by rw [gf,ge])
    by_cases empty : bs = []
    · rw [text.first.mpr empty,beq_self_eq_true] at pf
      simp only [allow,empty,ne_eq,not_true_eq_false,or_self,ite_false]
      exact labelReturn pf (by rw [gf,ge,gd,gc,gb,ga]; exact zero)
    rw [beq_eq_false_iff_ne.mpr (fun hz => empty (text.first.mp hz))] at pf
    simp only [ne_eq,empty,not_false_eq_true,or_true,ite_true]
    exact labelLength pf (by rw [hf.mem,hd.mem,gf,ge,src]; exact text)
      (by rw [dword,gf,ge]; exact ebx)
  · rw [beq_eq_false_iff_ne.mpr allow] at pd
    simp only [ne_eq,allow,not_false_eq_true,true_or,ite_true]
    exact labelLength pd (by rw [hd.mem,src]; exact text) ebx

theorem label_run (site : Binary.Site labelCode s 0x46de) (args : CalleeArgs s)
    (arg : dword s 7 = BitVec.ofNat 32 i) (small : i ≤ 65536) (lookup : MaybeString s.external i opt) :
    ∃ u, LabelDone s u (labelValue opt (dword s 6).toNat (dword s 2)) := by
  obtain ⟨t,p,keep⟩ := labelEnter site args
  obtain ⟨a,ha,ga⟩ := x46e4 p.toSite.start
  obtain ⟨b,hb,gb⟩ := x46e6 ha
  have val : dword a 7 = BitVec.ofNat 32 i := by
    rw [dword,ga]; change (gpr t 7).setWidth 32 = _
    rw [keep 7 (by decide) (by decide)]; exact arg
  rw [val,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := x46e8 hb
  have i0 : gpr b 0 = BitVec.ofNat 64 i := by rw [gb]; rfl
  rw [i0,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  obtain ⟨d,hd,gd⟩ := x46ec hc
  obtain ⟨e,he,ge⟩ := x46f3 hd
  rw [BitVec.xor_self] at ge
  have pe := p.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
    (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  have idx : gpr e 1 = rowIndex i := by rw [ge,gd,gc]; rfl
  have base : gpr e 6 = values := by rw [ge,gd]; rfl
  have ea : gpr e 6 + (gpr e 1 <<< (2 : Nat)) + 0 = cell i 0 := by rw [base,idx]; rfl
  obtain ⟨f,hf,gf,ff⟩ := x46f5 pe.toSite.start (pe.loaded.read (ea.symm ▸ cell_area small (by decide)))
  obtain ⟨g,hg,gg⟩ := x46f9 hf
  have := cell_nat small (k := 0) (by decide)
  have := args.room.1
  rw [ff,ea,pe.delta.load _ _ (by omega) (by unfold Spills; intros; omega)] at hg
  have pg := pe.later hg (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
  have zero : gpr g 0 = 0 := by rw [gg,gf,ge]; rfl
  cases lookup with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pg
    exact labelReturn pg zero
  | string kind str =>
    rw [show memLoad _ _ 32 = 3 from kind,beq_self_eq_true] at pg
    have cap : dword g 3 = dword s 6 := by
      rw [dword,gg,gf,ge,gd,gc,gb,ga]
      change ((dword t 6).setWidth 64).setWidth 32 = _
      rw [low32,dword,keep 6 (by decide) (by decide)]; rfl
    have flag : dword g 2 = dword s 2 := by
      rw [dword,gg,gf,ge,gd,gc,gb,ga]
      change (gpr t 2).setWidth 32 = _
      rw [keep 2 (by decide) (by decide)]; rfl
    exact labelString pg str (by rw [gg,gf,idx]) (by rw [gg,gf,base]) cap flag zero

end JobChannel.HTTPS.Agent.ServiceElf.Decode
