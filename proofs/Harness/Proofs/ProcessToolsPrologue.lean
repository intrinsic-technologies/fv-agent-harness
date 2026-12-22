import Harness.Proofs.ProcessToolsStart

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open ToolsElf (preludeCode preludeFound setupCode setupFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : CPU} {i j top : Nat} {c : Region} {pos bp : Word}

def StackBelow (top a : Nat) : Prop := 0x103ef0000 ≤ a ∧ a < top

structure Stacked (c : Region) (s t : CPU) (i : Nat) (pos bp : Word) (top : Nat) : Prop where
  site : Binary.Site c t i
  path : ToolsTrace.LocalPath c s t
  mem : Loaded t.external
  delta : Changed s.external t.external (StackBelow top)
  sp : stackPtr t = pos
  rbp : gpr t 5 = bp
  keep : ∀ r : Reg, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r

theorem Stacked.save (h : Stacked c s t i pos bp top) (found : c.found ToolsElf.image)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := Mem) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := Mem) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (bound : 0x103ef0000 ≤ (pos-8).toNat ∧ (pos-8).toNat+8 ≤ top ∧ top ≤ 0x103ff0000 := by decide)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .save := by kernel_rfl) :
    ∃ u, Stacked c s u j (pos-8) bp top ∧ memLoad u.external (pos-8) 64 = gpr t d ∧
      Changed t.external u.external (SpanAt (pos-8) 8) := by
  have addr : pushAddr t = pos-8 := by rw [pushAddr,h.sp]
  have room : DataWritable t (pushAddr t) 8 := h.mem.write (.inr (by rw [addr]; omega))
  obtain ⟨u,w⟩ := ToolsTrace.pushReg h.site room j d len run exactly base bytes dest raw flow access
  have change8 : Changed t.external u.external (SpanAt (pos-8) 8) := by
    rw [w.mem,addr]
    exact change _ _ _ (by omega)
  have mem := change8.live h.mem
  refine ⟨u,⟨⟨w.ready,w.rip,h.site.wide,mem.code found⟩,
    h.path.join (.cons (by rw [Member,h.site.rip]; exact range) w.trace (.nil _)),mem,
    h.delta.trans (change8.widen ?_),w.sp.trans addr,(w.keep 5 (by decide)).trans h.rbp,
    fun r a b => (w.keep r (by simpa using a)).trans (h.keep r a b)⟩,
    by rw [← addr]; exact w.slot,change8⟩
  unfold SpanAt StackBelow
  intros
  omega

private theorem preludeFrame (mem : Loaded s.external) (ready : ReadyToStep s)
    (ip : s.RIP = pcAt 0x20) (sp : stackPtr s = 0x103feffb8) :
    ∃ t, Stacked preludeCode s t 0x2e 0x103feff80 0x103feffb0 0x103feffb8 := by
  have h0 : Stacked preludeCode s s 0x20 0x103feffb8 (gpr s 5) 0x103feffb8 :=
    ⟨⟨ready,ip,wide,mem.code preludeFound⟩,.nil _,mem,.refl,sp,rfl,fun _ _ _ => rfl⟩
  obtain ⟨u1,h1,_⟩ := h0.save preludeFound 0x21 5 1
    (push_r64_effect_step_data 0x100000020 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000020 0x55 (by decide)) rfl rfl rfl
  obtain ⟨u2,p,e⟩ := ToolsTrace.exec h1.site.tracked 0x24
    (mov_r64_r64_effect_step 0x100000021 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000021 0x48 0xe5 (by decide) (by decide))
    h1.site.rip rfl rfl rfl rfl
  have sp2 : stackPtr u2 = stackPtr u1 :=
    e.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
  have bp2 : gpr u2 5 = stackPtr u1 := e.writes
  have h2 : Stacked preludeCode s u2 0x24 0x103feffb0 0x103feffb0 0x103feffb8 := by
    refine ⟨p.toSite,h1.path.join p.route,by rw [p.mem]; exact h1.mem,
      by rw [p.mem]; exact h1.delta,sp2.trans h1.sp,bp2.trans h1.sp,?_⟩
    intro r n4 n5
    have keep : gpr u2 r = gpr u1 r :=
      e.agrees.agree (.reg r) (by change _ ∉ [Component.reg 5,.rip]; simp; exact n5) rfl
    exact keep.trans (h1.keep r n4 n5)
  obtain ⟨u3,h3,_⟩ := h2.save preludeFound 0x26 15 2
    (push_r64_rex_effect_step_data 0x100000024 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000024 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u4,h4,_⟩ := h3.save preludeFound 0x28 14 2
    (push_r64_rex_effect_step_data 0x100000026 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000026 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u5,h5,_⟩ := h4.save preludeFound 0x2a 13 2
    (push_r64_rex_effect_step_data 0x100000028 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000028 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u6,h6,_⟩ := h5.save preludeFound 0x2c 12 2
    (push_r64_rex_effect_step_data 0x10000002a 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000002a 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u7,h7,_⟩ := h6.save preludeFound 0x2d 3 1
    (push_r64_effect_step_data 0x10000002c 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000002c 0x53 (by decide)) rfl rfl rfl
  obtain ⟨u8,h8,_⟩ := h7.save preludeFound 0x2e 0 1
    (push_r64_effect_step_data 0x10000002d 0x50 (by decide))
    (push_r64_effect_exact_data 0x10000002d 0x50 (by decide)) rfl rfl rfl
  exact ⟨u8,h8⟩

private theorem setupFrame (mem : Loaded s.external) (ready : ReadyToStep s)
    (ip : s.RIP = pcAt 0x1750) (sp : stackPtr s = 0x103feff78) :
    ∃ t, Stacked setupCode s t 0x175d 0x103feff48 0x103feff70 0x103feff78 ∧
      memLoad t.external 0x103feff70 64 = gpr s 5 := by
  have h0 : Stacked setupCode s s 0x1750 0x103feff78 (gpr s 5) 0x103feff78 :=
    ⟨⟨ready,ip,wide,mem.code setupFound⟩,.nil _,mem,.refl,sp,rfl,fun _ _ _ => rfl⟩
  obtain ⟨u1,h1,saved,_⟩ := h0.save setupFound 0x1751 5 1
    (push_r64_effect_step_data 0x100001750 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001750 0x55 (by decide)) rfl rfl rfl
  obtain ⟨u2,p,e⟩ := ToolsTrace.exec h1.site.tracked 0x1754
    (mov_r64_r64_effect_step 0x100001751 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001751 0x48 0xe5 (by decide) (by decide))
    h1.site.rip rfl rfl rfl rfl
  have sp2 : stackPtr u2 = stackPtr u1 :=
    e.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
  have bp2 : gpr u2 5 = stackPtr u1 := e.writes
  have h2 : Stacked setupCode s u2 0x1754 0x103feff70 0x103feff70 0x103feff78 := by
    refine ⟨p.toSite,h1.path.join p.route,by rw [p.mem]; exact h1.mem,
      by rw [p.mem]; exact h1.delta,sp2.trans h1.sp,bp2.trans h1.sp,?_⟩
    intro r n4 n5
    have keep : gpr u2 r = gpr u1 r :=
      e.agrees.agree (.reg r) (by change _ ∉ [Component.reg 5,.rip]; simp; exact n5) rfl
    exact keep.trans (h1.keep r n4 n5)
  obtain ⟨u3,h3,_,d3⟩ := h2.save setupFound 0x1756 15 2
    (push_r64_rex_effect_step_data 0x100001754 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001754 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u4,h4,_,d4⟩ := h3.save setupFound 0x1758 14 2
    (push_r64_rex_effect_step_data 0x100001756 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001756 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u5,h5,_,d5⟩ := h4.save setupFound 0x175a 13 2
    (push_r64_rex_effect_step_data 0x100001758 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001758 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u6,h6,_,d6⟩ := h5.save setupFound 0x175c 12 2
    (push_r64_rex_effect_step_data 0x10000175a 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000175a 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u7,h7,_,d7⟩ := h6.save setupFound 0x175d 3 1
    (push_r64_effect_step_data 0x10000175c 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000175c 0x53 (by decide)) rfl rfl rfl
  refine ⟨u7,h7,?_⟩
  have kept : Changed u2.external u7.external (StackBelow 0x103feff70) := by
    refine ((((d3.widen ?_).trans (d4.widen ?_)).trans
      (d5.widen ?_)).trans (d6.widen ?_)).trans (d7.widen ?_)
    · change ∀ i, 0x103feff68 ≤ i ∧ i < 0x103feff70 → StackBelow _ i
      unfold StackBelow; intros; omega
    · change ∀ i, 0x103feff60 ≤ i ∧ i < 0x103feff68 → StackBelow _ i
      unfold StackBelow; intros; omega
    · change ∀ i, 0x103feff58 ≤ i ∧ i < 0x103feff60 → StackBelow _ i
      unfold StackBelow; intros; omega
    · change ∀ i, 0x103feff50 ≤ i ∧ i < 0x103feff58 → StackBelow _ i
      unfold StackBelow; intros; omega
    · change ∀ i, 0x103feff48 ≤ i ∧ i < 0x103feff50 → StackBelow _ i
      unfold StackBelow; intros; omega
  rw [kept.load _ _ (by decide) (by
    have val : (0x103feff70 : Word).toNat = 0x103feff70 := rfl
    unfold StackBelow; intros; omega),p.mem]
  exact saved

private theorem at1761 (h : ToolsTrace.Cursor setupCode u s 0x1761) :
    ∃ t, ToolsTrace.Cursor setupCode u t 0x1767 ∧
      gpr t = setReg (gpr s) 12 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1767
    (mov_r32_imm32_rex_effect_step 0x100001761 0x41 0xbc (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100001761 0x41 0xbc (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem at1767 (h : ToolsTrace.Cursor setupCode u s 0x1767) :
    ∃ t, ToolsTrace.Cursor setupCode u t 0x1769 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1769
    (xor_r32_r32_effect_step 0x100001767 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001767 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem at1769 (h : ToolsTrace.Cursor setupCode u s 0x1769) :
    ∃ t, ToolsTrace.Cursor setupCode u t 0x1770 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1770
    (nop_m_effect_step 0x100001769 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001769 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

structure InstallEntry (s : CPU) : Prop where
  site : Binary.Site setupCode s 0x1770
  mem : Loaded s.external
  sp : stackPtr s = 0x103feff30
  bp : gpr s 5 = 0x103feff70
  success : gpr s 12 = 1
  index : gpr s 3 = 0
  ret : memLoad s.external 0x103feff78 64 = pcAt 0x33
  saved : memLoad s.external 0x103feff70 64 = 0x103feffb0

private theorem setup_start (mem : Loaded s.external) (ready : ReadyToStep s)
    (ip : s.RIP = pcAt 0x1750) (sp : stackPtr s = 0x103feff78)
    (ret : memLoad s.external 0x103feff78 64 = pcAt 0x33)
    (bp : gpr s 5 = 0x103feffb0) :
    ∃ t, ToolsTrace.LocalPath setupCode s t ∧ InstallEntry t ∧
      Changed s.external t.external (StackBelow 0x103feff78) := by
  obtain ⟨a,h,saved⟩ := setupFrame mem ready ip sp
  obtain ⟨b,q,e⟩ := ToolsTrace.exec h.site.tracked 0x1761
    (sub_r64_imm8_effect_step 0x10000175d 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x10000175d 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    h.site.rip rfl rfl rfl rfl
  have spb : stackPtr b = stackPtr a - 0x18 := e.writes
  have bpb : gpr b 5 = gpr a 5 := e.agrees.agree (.reg 5)
    (by change _ ∉ [Component.reg 4,.flags,.rip]; decide) rfl
  obtain ⟨p,p0,e0⟩ := at1761 q
  obtain ⟨r,p1,e1⟩ := at1767 p0
  obtain ⟨t,p2,e2⟩ := at1769 p1
  have d : Changed s.external t.external (StackBelow 0x103feff78) := by
    rw [p2.mem]
    exact h.delta
  refine ⟨t,h.path.join p2.route,⟨p2.toSite,d.live mem,?_,?_,?_,?_,?_,?_⟩,d⟩
  · change gpr t 4 = _
    simp only [e2,e1,e0,setReg]
    exact spb.trans (by rw [h.sp]; rfl)
  · simp only [e2,e1,e0,setReg]
    exact bpb.trans h.rbp
  · simp only [e2,e1,e0,setReg] <;> rfl
  · simp only [e2,e1,e0,setReg,dword,BitVec.xor_self] <;> rfl
  · rw [d.load _ _ (by decide) (by
    have val : (0x103feff78 : Word).toNat = 0x103feff78 := rfl
    unfold StackBelow; intros; omega),ret]
  · rw [p2.mem,saved,bp]

theorem main_setup (mem : Loaded s.external) (ready : ReadyToStep s)
    (ip : s.RIP = pcAt 0x20) (sp : stackPtr s = 0x103feffb8) :
    ∃ a t, ToolsTrace.LocalPath preludeCode s a ∧ ToolsTrace.LocalPath setupCode a t ∧
      InstallEntry t ∧ Changed s.external t.external (StackBelow 0x103feffb8) := by
  obtain ⟨a,h⟩ := preludeFrame mem ready ip sp
  have addr : pushAddr a = 0x103feff78 := by rw [pushAddr,h.sp]; rfl
  have room : DataWritable a (pushAddr a) 8 := h.mem.write (by rw [addr]; unfold Area; decide)
  obtain ⟨b,w⟩ := ToolsTrace.direct h.site room 0x1750 0x33 0x171d rfl rfl rfl rfl (by decide)
  have change8 : Changed a.external b.external (SpanAt 0x103feff78 8) := by
    rw [w.mem,addr]
    exact change _ _ _ (by decide)
  have ret := w.slot
  rw [addr] at ret
  obtain ⟨t,path,entry,d⟩ := setup_start (change8.live h.mem) w.ready w.rip (w.sp.trans addr)
    ret ((w.keep 5 (by decide)).trans h.rbp)
  refine ⟨b,t,h.path.join (.cons (by rw [Member,h.site.rip]; decide) w.trace (.nil _)),path,
    entry,(h.delta.trans (change8.widen ?_)).trans (d.widen ?_)⟩
  · unfold StackBelow SpanAt
    have val : (0x103feff78 : Word).toNat = 0x103feff78 := rfl
    intros
    omega
  · unfold StackBelow
    intros
    omega

end JobChannel.HTTPS.Agent.ProcessTools
