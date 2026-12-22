import Harness.Proofs.ProcessToolsFileArgs
import Harness.Proofs.ProcessToolsStackWords
import Harness.Proofs.ToolsElfInvoke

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

open ToolsElf (installCode installFound)

def savedFile (t : CPU) : List Word :=
  [gpr t 3,gpr t 12,gpr t 14,gpr t 15,gpr t 5,pcAt 0x1861]

private theorem saveFile (mem : Loaded s.external) (ready : ReadyToStep s)
    (ip : s.RIP = pcAt 0x21d0) (sp : stackPtr s = 0x103feff28)
    (top : memLoad s.external 0x103feff28 64 = pcAt 0x1861) :
    ∃ t, Stacked installCode s t 0x21db 0x103feff00 0x103feff20 0x103feff28 ∧
      StackWords t.external 0x103feff00 (savedFile s) := by
  have h0 : Stacked installCode s s 0x21d0 0x103feff28 (gpr s 5) 0x103feff28 :=
    ⟨⟨ready,ip,wide,mem.code installFound⟩,.nil _,mem,.refl,sp,rfl,fun _ _ _ => rfl⟩
  obtain ⟨u1,h1,val1,d1⟩ := h0.save installFound 0x21d1 5 1
    (push_r64_effect_step_data 0x1000021d0 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000021d0 0x55 (by decide)) rfl rfl rfl
  obtain ⟨u2,p,e⟩ := ToolsTrace.exec h1.site.tracked 0x21d4
    (mov_r64_r64_effect_step 0x1000021d1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000021d1 0x48 0xe5 (by decide) (by decide))
    h1.site.rip rfl rfl rfl rfl
  have sp2 : stackPtr u2 = stackPtr u1 :=
    e.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
  have bp2 : gpr u2 5 = stackPtr u1 := e.writes
  have h2 : Stacked installCode s u2 0x21d4 0x103feff20 0x103feff20 0x103feff28 := by
    refine ⟨p.toSite,h1.path.join p.route,by rw [p.mem]; exact h1.mem,
      by rw [p.mem]; exact h1.delta,sp2.trans h1.sp,bp2.trans h1.sp,?_⟩
    intro r n4 n5
    have keep : gpr u2 r = gpr u1 r :=
      e.agrees.agree (.reg r) (by change _ ∉ [Component.reg 5,.rip]; simp; exact n5) rfl
    exact keep.trans (h1.keep r n4 n5)
  obtain ⟨u3,h3,val3,d3⟩ := h2.save installFound 0x21d6 15 2
    (push_r64_rex_effect_step_data 0x1000021d4 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000021d4 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u4,h4,val4,d4⟩ := h3.save installFound 0x21d8 14 2
    (push_r64_rex_effect_step_data 0x1000021d6 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000021d6 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u6,h6,val6,d6⟩ := h4.save installFound 0x21da 12 2
    (push_r64_rex_effect_step_data 0x1000021d8 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000021d8 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨u7,h7,val7,d7⟩ := h6.save installFound 0x21db 3 1
    (push_r64_effect_step_data 0x1000021da 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000021da 0x53 (by decide)) rfl rfl rfl
  have w1 := (StackWords.single top).push val1 d1
  have w2 : StackWords u2.external 0x103feff20 [gpr s 5,pcAt 0x1861] := by
    rw [p.mem]
    exact w1
  rw [h2.keep 15 (by decide) (by decide)] at val3
  rw [h3.keep 14 (by decide) (by decide)] at val4
  rw [h4.keep 12 (by decide) (by decide)] at val6
  rw [h6.keep 3 (by decide) (by decide)] at val7
  have w3 := w2.push val3 d3
  have w4 := w3.push val4 d4
  have w6 := w4.push val6 d6
  exact ⟨u7,h7,w6.push val7 d7⟩

structure OpenTrap (t a u : CPU) (e : Entry) : Prop where
  push : ToolsTrace.Pushed t a 0x21d0 (pcAt 0x1861)
  path : ToolsTrace.LocalPath installCode a u
  site : Binary.Site installCode u 0x21f0
  diff : Changed t.external u.external Below
  stack : StackWords u.external 0x103feff00 (savedFile t)
  sp : stackPtr u = 0x103feff00
  bp : gpr u 5 = 0x103feff20
  nr : gpr u 0 = 4
  pathArg : gpr u 7 = pcAt e.addr
  flags : gpr u 6 = 0x241
  mode : gpr u 2 = word e.mode
  size : gpr u 8 = word e.size
  contents : gpr u 9 = pcAt e.data
  chmod : gpr u 3 = word e.mode

theorem FileCall.start (h : FileCall t i e v) :
    ∃ a u, OpenTrap t a u e := by
  have pos : pushAddr t = 0x103feff28 := by rw [pushAddr,h.sp]; rfl
  obtain ⟨a,push⟩ := call185c_traced h.site
    (h.mem.write (by rw [pos]; unfold Area; decide))
  have d : Changed t.external a.external Below := by
    rw [push.mem,pos]
    exact (change _ _ _ (by decide)).widen (by
      have : (0x103feff28 : Word).toNat = 0x103feff28 := rfl
      unfold SpanAt Below StackBelow
      intros
      omega)
  obtain ⟨b,saved,stack⟩ := saveFile (d.live h.mem) push.ready push.rip (push.sp.trans pos)
    (by rw [← pos,push.slot])
  have stay (r : Reg) (n4 : r ≠ 4) (n5 : r ≠ 5) : gpr b r = gpr t r :=
    (saved.keep r n4 n5).trans (push.keep r (by simpa using n4))
  have savedEq : savedFile a = savedFile t := by
    unfold savedFile
    rw [push.keep 3 (by decide),push.keep 12 (by decide),push.keep 14 (by decide),
      push.keep 15 (by decide),push.keep 5 (by decide)]
  have small := (fileRange (List.mem_of_getElem? h.entry)).1
  have mode : (dword b 6).setWidth 64 = word e.mode := by
    rw [dword,stay 6 (by decide) (by decide),h.mode,shrink32 small,widen32 small]
  obtain ⟨u,p,nr,ptr,flags,arg,size,data,bx,keep⟩ := ToolsElf.openInstall_traced saved.site
  refine ⟨a,u,push,saved.path.join p.route,p.toSite,?_,?_,
    (keep 4 (by decide)).trans saved.sp,(keep 5 (by decide)).trans saved.rbp,
    nr,ptr.trans ((stay 7 (by decide) (by decide)).trans h.pathArg),flags,arg.trans mode,
    size.trans ((stay 1 (by decide) (by decide)).trans h.size),
    data.trans ((stay 2 (by decide) (by decide)).trans h.contents),bx.trans mode⟩
  · rw [p.mem]
    exact d.trans (saved.delta.widen (by unfold Below StackBelow; intros; omega))
  · rw [p.mem,← savedEq]
    exact stack

end JobChannel.HTTPS.Agent.ProcessTools.Installer
