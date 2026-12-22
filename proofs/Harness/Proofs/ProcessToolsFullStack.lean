import Harness.Proofs.ProcessToolsFullOps
import Harness.Proofs.ProcessToolsOpenBack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word shrink32 widen32)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u b y : CPU} {m : Mem} {e : Entry} {i j k : Nat} {v : BitVec 32}

open ToolsElf (fullCode fullFound)

def savedFull (t : CPU) : List Word :=
  [gpr t 3,gpr t 14,gpr t 15,gpr t 5,pcAt 0x220e]

private theorem saveFull (mem : Loaded s.external) (ready : ReadyToStep s)
    (ip : s.RIP = pcAt 0x1039) (sp : stackPtr s = 0x103fefef8)
    (top : memLoad s.external 0x103fefef8 64 = pcAt 0x220e) :
    ∃ t, Stacked fullCode s t 0x1043 0x103fefed0 0x103fefef0 0x103fefef8 ∧
      StackWords t.external 0x103fefed8 (savedFull s) := by
  have h0 : Stacked fullCode s s 0x1039 0x103fefef8 (gpr s 5) 0x103fefef8 :=
    ⟨⟨ready,ip,wide,mem.code fullFound⟩,.nil _,mem,.refl,sp,rfl,fun _ _ _ => rfl⟩
  obtain ⟨u1,h1,val1,d1⟩ := h0.save fullFound 0x103a 5 1
    (push_r64_effect_step_data 0x100001039 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001039 0x55 (by decide)) rfl rfl rfl
  obtain ⟨u2,p,e⟩ := ToolsTrace.exec h1.site.tracked 0x103d
    (mov_r64_r64_effect_step 0x10000103a 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000103a 0x48 0xe5 (by decide) (by decide))
    h1.site.rip rfl rfl rfl rfl
  have sp2 : stackPtr u2 = stackPtr u1 :=
    e.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
  have bp2 : gpr u2 5 = stackPtr u1 := e.writes
  have h2 : Stacked fullCode s u2 0x103d 0x103fefef0 0x103fefef0 0x103fefef8 := by
    refine ⟨p.toSite,h1.path.join p.route,by rw [p.mem]; exact h1.mem,
      by rw [p.mem]; exact h1.delta,sp2.trans h1.sp,bp2.trans h1.sp,?_⟩
    intro r n4 n5
    have keep : gpr u2 r = gpr u1 r :=
      e.agrees.agree (.reg r) (by change _ ∉ [Component.reg 5,.rip]; simp; exact n5) rfl
    exact keep.trans (h1.keep r n4 n5)
  obtain ⟨u3,h3,val3,d3⟩ := h2.save fullFound 0x103f 15 2
    (push_r64_rex_effect_step_data 0x10000103d 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000103d 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u4,h4,val4,d4⟩ := h3.save fullFound 0x1041 14 2
    (push_r64_rex_effect_step_data 0x10000103f 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000103f 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u5,h5,val5,d5⟩ := h4.save fullFound 0x1042 3 1
    (push_r64_effect_step_data 0x100001041 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001041 0x53 (by decide)) rfl rfl rfl
  obtain ⟨u6,h6,_,d6⟩ := h5.save fullFound 0x1043 0 1
    (push_r64_effect_step_data 0x100001042 0x50 (by decide))
    (push_r64_effect_exact_data 0x100001042 0x50 (by decide)) rfl rfl rfl
  have w1 := (StackWords.single top).push val1 d1
  have w2 : StackWords u2.external 0x103fefef0 [gpr s 5,pcAt 0x220e] := by
    rw [p.mem]
    exact w1
  rw [h2.keep 15 (by decide) (by decide)] at val3
  rw [h3.keep 14 (by decide) (by decide)] at val4
  rw [h4.keep 3 (by decide) (by decide)] at val5
  have w3 := w2.push val3 d3
  have w4 := w3.push val4 d4
  have w5 : StackWords u5.external 0x103fefed8 (savedFull s) := w4.push val5 d5
  refine ⟨u6,h6,w5.keep d6 ?_⟩
  change ∀ i, 0x103fefed0 ≤ i ∧ i < 0x103fefed8 → i < 0x103fefed8
  exact fun _ hit => hit.2

abbrev FullArea := StackBelow 0x103feff00

structure FullFrame (y u : CPU) : Prop where
  diff : Changed y.external u.external FullArea
  stack : StackWords u.external 0x103fefed8 (savedFull y)
  sp : stackPtr u = 0x103fefed0
  bp : gpr u 5 = 0x103fefef0
  saved12 : gpr u 12 = gpr y 12
  saved13 : gpr u 13 = gpr y 13

structure Writing (y u : CPU) (e : Entry) (fd : Word) (pc count : Nat) : Prop
    extends FullFrame y u where
  site : Binary.Site fullCode u pc
  total : gpr u 9 = word e.size
  data : gpr u 10 = pcAt e.data
  out : gpr u 3 = fd
  progress : gpr u 8 = word count
  pollfd : gpr u 14 = 0x103fefed0
  remaining : count < e.size

theorem FullCall.enter {fd : Word} (h : FullCall t y e fd) (mem : Loaded t.external)
    (entry : e ∈ manifest) : ∃ u, Path OffGate y u ∧ Writing y u e fd 0x1060 0 := by
  have addr : pushAddr y = 0x103fefef8 := by rw [pushAddr,h.sp]; rfl
  have live := h.diff.live mem
  obtain ⟨a,push⟩ := ToolsElf.call2209_traced h.site
    (live.write (by rw [addr]; unfold Area; decide))
  have first : Changed y.external a.external FullArea := by
    rw [push.mem,addr]
    exact (change _ _ _ (by decide)).widen (by
      change ∀ j, 0x103fefef8 ≤ j ∧ j < 0x103feff00 → StackBelow _ j
      unfold StackBelow
      intros
      omega)
  have loaded := first.live live
  have small := (fileRange entry).2.1
  have pos := (fileRange entry).2.2.1
  have nz : gpr a 2 ≠ 0 := by
    rw [push.keep 2 (by decide),h.size]
    intro bad
    have size := JobChannel.Controller.natWord (i := e.size) (by omega)
    rw [bad] at size
    exact (Nat.ne_of_gt pos) size.symm
  obtain ⟨b,q,regs⟩ := Full.nonempty ⟨push.ready,push.rip,h.site.wide,loaded.code fullFound⟩ nz
  have sp : stackPtr b = 0x103fefef8 := by
    have same : stackPtr b = stackPtr a := congrFun regs 4
    exact same.trans (push.sp.trans addr)
  obtain ⟨c,save,stack⟩ := saveFull (s := b) (by rw [q.mem]; exact loaded) q.ready q.rip sp
    (by rw [q.mem,← addr,push.slot])
  obtain ⟨u,path,len,data,out,zero,poll,keep⟩ := Full.setupRegs save.site
  have prior (d : Reg) (n4 : d ≠ 4) : gpr b d = gpr y d :=
    (congrFun regs d).trans (push.keep d (by simpa using n4))
  have value (d : Reg) (n4 : d ≠ 4) (n5 : d ≠ 5) : gpr c d = gpr y d :=
    (save.keep d n4 n5).trans (prior d n4)
  have saved : savedFull b = savedFull y := by
    unfold savedFull
    rw [prior 3 (by decide),prior 14 (by decide),prior 15 (by decide),prior 5 (by decide)]
  have frame : FullFrame y u := by
    refine ⟨?_,?_,(keep 4 (by decide)).trans save.sp,(keep 5 (by decide)).trans save.rbp,
      (keep 12 (by decide)).trans (value 12 (by decide) (by decide)),
      (keep 13 (by decide)).trans (value 13 (by decide) (by decide))⟩
    · have start : Changed y.external b.external FullArea := by rw [q.mem]; exact first
      rw [path.mem]
      exact start.trans (save.delta.widen (by unfold FullArea StackBelow; intros; omega))
    · rw [path.mem,← saved]
      exact stack
  have off : OffGate y := by unfold OffGate; rw [h.site.rip]; decide
  refine ⟨u,.cons off push.trace (.early (.ofLocal ((q.route.join save.path).join path.route))),
    frame,path.toSite,len.trans ((value 2 (by decide) (by decide)).trans h.size),
    data.trans ((value 6 (by decide) (by decide)).trans h.contents),
    out.trans ((value 7 (by decide) (by decide)).trans h.out),zero,?_,pos⟩
  rw [poll,save.rbp]
  rfl

end JobChannel.HTTPS.Agent.ProcessTools.Installer
