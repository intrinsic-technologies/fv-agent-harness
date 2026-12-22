import Harness.Proofs.ElfHeader

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

variable {f : Body .validate} {file : FileData} {z : Prop}

structure ValidateAccess (f : Body .validate) (depth : Nat) (file : FileData) : Prop where
  headers : HeaderAccess f
  at205f18 : Guard f op205f18
  at205f26 : Guard f op205f26
  at205f2e : Guard f op205f2e
  at205f3d : Guard f op205f3d
  args205f3d : Calls f 0x203380 0x205f42 (FileArgs f depth)
  at205f50 : Guard f op205f50
  at205f79 : Guard f op205f79
  args205f79 : Calls f 0x206e60 0x205f7e (MemArgs f)
  at205f7e : Guard f op205f7e
  at205f8b : Guard f op205f8b
  at205f98 : Guard f op205f98
  at205fa5 : Guard f op205fa5
  at205fb2 : Guard f op205fb2
  at205fbf : Guard f op205fbf
  at205fcc : Guard f op205fcc
  at205fda : Guard f op205fda
  at205fe8 : Guard f op205fe8
  at205ff6 : Guard f op205ff6
  at206011 : Guard f op206011
  args206011 : Calls f 0x206240 0x206016 ((fun j => Cell (M f.r j) (R f.r j 4-8)))
  at206028 : Guard f op206028
  args206028 : Calls f 0x2061b0 0x20602d (ReadArgs f depth file)
  at20603b : Guard f op20603b
  args20603b : Calls f 0x206240 0x206040 ((fun j => Cell (M f.r j) (R f.r j 4-8)))
  at206040 : Guard f op206040
  at206054 : Guard f op206054
  at206058 : Guard f op206058
  at206074 : Guard f op206074
  at206078 : Guard f op206078
  at206082 : Guard f op206082
  at206086 : Guard f op206086
  at20608a : Guard f op20608a
  at20608e : Guard f op20608e
  at2060b0 : Guard f op2060b0
  at2060b4 : Guard f op2060b4
  at2060bc : Guard f op2060bc
  at2060c7 : Guard f op2060c7
  args2060c7 : Calls f 0x206250 0x2060cc ((fun j => Cell (M f.r j) (R f.r j 4-8)))
  at2060db : Guard f op2060db
  args2060db : Calls f 0x206240 0x2060e0 ((fun j => Cell (M f.r j) (R f.r j 4-8)))
  at2060e0 : Guard f op2060e0
  at2060e4 : Guard f op2060e4
  at2060eb : Guard f op2060eb
  at206101 : Guard f op206101
  at206105 : Guard f op206105
  at206110 : Guard f op206110
  at206114 : Guard f op206114
  at20611c : Guard f op20611c
  at206120 : Guard f op206120
  at206124 : Guard f op206124
  at206128 : Guard f op206128
  at206150 : Guard f op206150
  at206157 : Guard f op206157
  at20615e : Guard f op20615e
  at206175 : Guard f op206175
  at206187 : Guard f op206187
  at20618b : Guard f op20618b
  at20618e : Guard f op20618e
  at206192 : Guard f op206192

theorem validateLoop (o : Ordinary f.r) (g : ValidateAccess f depth file)
    (go206150 : From f 0x206150 z) : From f 0x20608e z := by
  refine countLoop (d := 12) (z := z) (p := 0x20608e) ?_
  intro first start back
  let index := R f.r first 12
  have bound := (g.at20608e start).limit
  change (index + 0#64).toNat + 4 ≤ 2^32 at bound
  rw [BitVec.add_zero] at bound
  have go20612c : Counted f 0x20612c 12 index z := by
    intro j h tag
    have v := h.step o op20612c rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+1) 0x20612f := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op20612f rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+2) (if cc (stage f.r (j+1)) 5 then 0x206150 else 0x206131) := v.1
    have tag := (v.2 12 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact go206150 hit
    have v := h.step o op206131 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+3) 0x206134 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206134 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+4) 0x206138 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have inc : Changed f.r (j+4) f.root 0x20613c 12 (R f.r (j+4) 12+56) :=
      Trap.add64Imm8Step o h.dest 0x49 0xc4 0x38 (by decide) rfl rfl b206138
    have tag : R f.r (j+5) 12 = index+56 := inc.val.trans (congrArg (·+56) tag)
    have h : Point f (j+5) 0x20613c :=
      (h.step o op206138 rfl trivial (by decide) (fun _ => by decide)).1
    have v := h.step o op20613c rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+6) 0x206140 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206140 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+7) 0x206143 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206143 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+8) 0x206146 := v.1
    have tag' := (v.2 12 (by decide)).trans tag
    have v := h.step o op206146 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+9) 0x20614a := v.1
    have eq := (v.2 12 (by decide)).trans tag'
    have v := h.step o op20614a rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+10) (if cc (stage f.r (j+9)) 5 then 0x20608e else 0x206150) := v.1
    rcases pointCases h with hit | done
    · have eq' : R f.r (j+10) 12 = index+56 := (v.2 12 (by decide)).trans eq
      exact back hit (counterAdvance eq' (by decide) (by change index.toNat + 56 < _; omega))
    exact go206150 done
  have go206119 : Counted f 0x206119 12 index z := by
    intro j h tag
    have v := h.step o op206119 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+1) 0x20611c := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op20611c rfl (g.at20611c h) (by decide) (fun _ => by decide)
    have h : Point f (j+2) 0x206120 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206120 rfl (g.at206120 h) (by decide) (fun _ => by decide)
    have h : Point f (j+3) 0x206124 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206124 rfl (g.at206124 h) (by decide) (fun _ => by decide)
    have h : Point f (j+4) 0x206128 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206128 rfl (g.at206128 h) (by decide) (fun _ => by decide)
    have h : Point f (j+5) 0x20612c := v.1
    have tag := (v.2 12 (by decide)).trans tag
    exact go20612c h tag
  have go2060a6 : Counted f 0x2060a6 12 index z := by
    intro j h tag
    have v := h.step o op2060a6 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+1) 0x2060ab := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060ab rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+2) 0x2060ae := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060ae rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+3) (if cc (stage f.r (j+2)) 5 then 0x20612c else 0x2060b0) := v.1
    have tag := (v.2 12 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact go20612c hit tag
    have v := h.step o op2060b0 rfl (g.at2060b0 h) (by decide) (fun _ => by decide)
    have h : Point f (j+4) 0x2060b4 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060b4 rfl (g.at2060b4 h) (by decide) (fun _ => by decide)
    have h : Point f (j+5) 0x2060bc := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060bc rfl (g.at2060bc h) (by decide) (fun _ => by decide)
    have h : Point f (j+6) 0x2060c0 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060c0 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+7) 0x2060c3 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060c3 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+8) 0x2060c7 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have e : Pushed f.r (j+8) f.root 0x206250 (R f.r (j+8) 4-8) 0x2060cc :=
      call o h.dest rfl (g.at2060c7 h).1 0x184 b2060c7 (by decide)
    obtain ⟨j2060c7,h,keep⟩ := h.invoke e (g.at2060c7 h).2 (by decide)
      fun a => leaf206250 o g.headers a (g.args2060c7 a)
    have tag := (keep 12 (by decide) (by decide)).trans tag
    have v := h.step o op2060cc rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060c7+1) 0x2060d1 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060d1 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060c7+2) 0x2060d4 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060d4 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060c7+3) (if cc (stage f.r (j2060c7+2)) 5 then 0x206119 else 0x2060d6) := v.1
    have tag := (v.2 12 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact go206119 hit tag
    have v := h.step o op2060d6 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060c7+4) 0x2060db := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have e : Pushed f.r (j2060c7+4) f.root 0x206240 (R f.r (j2060c7+4) 4-8) 0x2060e0 :=
      call o h.dest rfl (g.at2060db h).1 0x160 b2060db (by decide)
    obtain ⟨j2060db,h,keep⟩ := h.invoke e (g.at2060db h).2 (by decide)
      fun a => leaf206240 o g.headers a (g.args2060db a)
    have tag := (keep 12 (by decide) (by decide)).trans tag
    have v := h.step o op2060e0 rfl (g.at2060e0 h) (by decide) (fun _ => by decide)
    have h : Point f (j2060db+1) 0x2060e4 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060e4 rfl (g.at2060e4 h) (by decide) (fun _ => by decide)
    have h : Point f (j2060db+2) 0x2060e8 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060e8 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+3) 0x2060eb := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060eb rfl (g.at2060eb h) (by decide) (fun _ => by decide)
    have h : Point f (j2060db+4) 0x2060ef := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060ef rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+5) 0x2060f1 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060f1 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+6) 0x2060f7 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060f7 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+7) 0x2060fb := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060fb rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+8) 0x2060fe := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060fe rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+9) 0x206101 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206101 rfl (g.at206101 h) (by decide) (fun _ => by decide)
    have h : Point f (j2060db+10) 0x206105 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206105 rfl (g.at206105 h) (by decide) (fun _ => by decide)
    have h : Point f (j2060db+11) 0x206109 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206109 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+12) 0x20610c := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op20610c rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+13) 0x206110 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206110 rfl (g.at206110 h) (by decide) (fun _ => by decide)
    have h : Point f (j2060db+14) 0x206114 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206114 rfl (g.at206114 h) (by decide) (fun _ => by decide)
    have h : Point f (j2060db+15) 0x206117 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206117 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j2060db+16) 0x206119 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    exact go206119 h tag
  have go20608e : Counted f 0x20608e 12 index z := by
    intro j h tag
    have v := h.step o op20608e rfl (g.at20608e h) (by decide) (fun _ => by decide)
    have h : Point f (j+1) 0x206092 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206092 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+2) 0x206094 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206094 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+3) 0x206097 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op206097 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+4) 0x20609a := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op20609a rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+5) (if cc (stage f.r (j+4)) 5 then 0x2060a6 else 0x20609c) := v.1
    have tag := (v.2 12 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact go2060a6 hit tag
    have v := h.step o op20609c rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+6) 0x2060a1 := v.1
    have tag := (v.2 12 (by decide)).trans tag
    have v := h.step o op2060a1 rfl trivial (by decide) (fun _ => by decide)
    have h : Point f (j+7) 0x20612c := v.1
    have tag := (v.2 12 (by decide)).trans tag
    exact go20612c h tag
  exact go20608e start rfl

theorem validateBody (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (g : ValidateAccess f depth file)
    (go206198 : From f 0x206198 z) (go206196 : From f 0x206196 z) :
    From f 0x205f18 z := by
  have go206182 : From f 0x206182 z := by
    intro j h
    have h : Point f (j+1) 0x206185 :=
      (h.step o op206182 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+2) (if cc (stage f.r (j+1)) 5 then 0x206198 else 0x206187) :=
      (h.step o op206185 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+3) 0x20618b :=
      (h.step o op206187 rfl (g.at206187 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+4) 0x20618e :=
      (h.step o op20618b rfl (g.at20618b h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+5) 0x206192 :=
      (h.step o op20618e rfl (g.at20618e h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+6) 0x206196 :=
      (h.step o op206192 rfl (g.at206192 h) (by decide) (fun _ => by decide)).1
    exact go206196 h
  have go20617b : From f 0x20617b z := by
    intro j h
    have h : Point f (j+1) 0x20617d :=
      (h.step o op20617b rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+2) 0x20617f :=
      (h.step o op20617d rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+3) 0x206182 :=
      (h.step o op20617f rfl trivial (by decide) (fun _ => by decide)).1
    exact go206182 h
  have go206150 : From f 0x206150 z := by
    intro j h
    have h : Point f (j+1) 0x206154 :=
      (h.step o op206150 rfl (g.at206150 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+2) 0x206157 :=
      (h.step o op206154 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+3) 0x20615b :=
      (h.step o op206157 rfl (g.at206157 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+4) 0x20615e :=
      (h.step o op20615b rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+5) 0x206162 :=
      (h.step o op20615e rfl (g.at20615e h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+6) 0x206169 :=
      (h.step o op206162 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+7) 0x206170 :=
      (h.step o op206169 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+8) 0x206173 :=
      (h.step o op206170 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+9) 0x206175 :=
      (h.step o op206173 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+10) 0x206179 :=
      (h.step o op206175 rfl (g.at206175 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+11) 0x206182 :=
      (h.step o op206179 rfl trivial (by decide) (fun _ => by decide)).1
    exact go206182 h
  have go20608e : From f 0x20608e z := validateLoop o g go206150
  have go206052 : From f 0x206052 z := by
    intro j h
    have h : Point f (j+1) 0x206054 :=
      (h.step o op206052 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+2) 0x206058 :=
      (h.step o op206054 rfl (g.at206054 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+3) 0x20605c :=
      (h.step o op206058 rfl (g.at206058 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+4) 0x206060 :=
      (h.step o op20605c rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+5) 0x206063 :=
      (h.step o op206060 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+6) 0x206066 :=
      (h.step o op206063 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+7) 0x20606c :=
      (h.step o op206066 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+8) 0x206072 :=
      (h.step o op20606c rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+9) 0x206074 :=
      (h.step o op206072 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+10) 0x206078 :=
      (h.step o op206074 rfl (g.at206074 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+11) 0x20607f :=
      (h.step o op206078 rfl (g.at206078 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+12) 0x206082 :=
      (h.step o op20607f rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+13) 0x206086 :=
      (h.step o op206082 rfl (g.at206082 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+14) 0x20608a :=
      (h.step o op206086 rfl (g.at206086 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+15) 0x20608e :=
      (h.step o op20608a rfl (g.at20608a h) (by decide) (fun _ => by decide)).1
    exact go20608e h
  have go20600c : From f 0x20600c z := by
    intro j h
    have h : Point f (j+1) 0x206011 :=
      (h.step o op20600c rfl trivial (by decide) (fun _ => by decide)).1
    have e : Pushed f.r (j+1) f.root 0x206240 (R f.r (j+1) 4-8) 0x206016 :=
      call o h.dest rfl (g.at206011 h).1 0x22a b206011 (by decide)
    obtain ⟨j206011,h,_⟩ := h.invoke e (g.at206011 h).2 (by decide)
      fun a => leaf206240 o g.headers a (g.args206011 a)
    have h : Point f (j206011+1) 0x20601a :=
      (h.step o op206016 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j206011+2) 0x20601d :=
      (h.step o op20601a rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j206011+3) 0x206022 :=
      (h.step o op20601d rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j206011+4) 0x206025 :=
      (h.step o op206022 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j206011+5) 0x206028 :=
      (h.step o op206025 rfl trivial (by decide) (fun _ => by decide)).1
    have e : Pushed f.r (j206011+5) f.root 0x2061b0 (R f.r (j206011+5) 4-8) 0x20602d :=
      call o h.dest rfl (g.at206028 h).1 0x183 b206028 (by decide)
    obtain ⟨j206028,h,_⟩ := h.invoke e (g.at206028 h).2 (by decide)
      fun a => readRun o cb a (g.args206028 a)
    have h : Point f (j206028+1) 0x206030 :=
      (h.step o op20602d rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j206028+2) (if cc (stage f.r (j206028+1)) 5 then 0x206198 else 0x206036) :=
      (h.step o op206030 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j206028+3) 0x20603b :=
      (h.step o op206036 rfl trivial (by decide) (fun _ => by decide)).1
    have e : Pushed f.r (j206028+3) f.root 0x206240 (R f.r (j206028+3) 4-8) 0x206040 :=
      call o h.dest rfl (g.at20603b h).1 0x200 b20603b (by decide)
    obtain ⟨j20603b,h,_⟩ := h.invoke e (g.at20603b h).2 (by decide)
      fun a => leaf206240 o g.headers a (g.args20603b a)
    have h : Point f (j20603b+1) 0x206044 :=
      (h.step o op206040 rfl (g.at206040 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j20603b+2) 0x206048 :=
      (h.step o op206044 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j20603b+3) 0x20604c :=
      (h.step o op206048 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j20603b+4) (if cc (stage f.r (j20603b+3)) 4 then 0x20617b else 0x206052) :=
      (h.step o op20604c rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go20617b hit
    exact go206052 h
  have go205f7e : From f 0x205f7e z := by
    intro j h
    have h : Point f (j+1) 0x205f85 :=
      (h.step o op205f7e rfl (g.at205f7e h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+2) (if cc (stage f.r (j+1)) 5 then 0x206198 else 0x205f8b) :=
      (h.step o op205f85 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+3) 0x205f92 :=
      (h.step o op205f8b rfl (g.at205f8b h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+4) (if cc (stage f.r (j+3)) 5 then 0x206198 else 0x205f98) :=
      (h.step o op205f92 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+5) 0x205f9f :=
      (h.step o op205f98 rfl (g.at205f98 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+6) (if cc (stage f.r (j+5)) 5 then 0x206198 else 0x205fa5) :=
      (h.step o op205f9f rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+7) 0x205fac :=
      (h.step o op205fa5 rfl (g.at205fa5 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+8) (if cc (stage f.r (j+7)) 5 then 0x206198 else 0x205fb2) :=
      (h.step o op205fac rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+9) 0x205fb9 :=
      (h.step o op205fb2 rfl (g.at205fb2 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+10) (if cc (stage f.r (j+9)) 5 then 0x206198 else 0x205fbf) :=
      (h.step o op205fb9 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+11) 0x205fc6 :=
      (h.step o op205fbf rfl (g.at205fbf h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+12) (if cc (stage f.r (j+11)) 5 then 0x206198 else 0x205fcc) :=
      (h.step o op205fc6 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+13) 0x205fd4 :=
      (h.step o op205fcc rfl (g.at205fcc h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+14) (if cc (stage f.r (j+13)) 5 then 0x206198 else 0x205fda) :=
      (h.step o op205fd4 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+15) 0x205fe2 :=
      (h.step o op205fda rfl (g.at205fda h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+16) (if cc (stage f.r (j+15)) 5 then 0x206198 else 0x205fe8) :=
      (h.step o op205fe2 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+17) 0x205ff0 :=
      (h.step o op205fe8 rfl (g.at205fe8 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+18) (if cc (stage f.r (j+17)) 5 then 0x206198 else 0x205ff6) :=
      (h.step o op205ff0 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+19) 0x205ffe :=
      (h.step o op205ff6 rfl (g.at205ff6 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+20) 0x206002 :=
      (h.step o op205ffe rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+21) 0x206006 :=
      (h.step o op206002 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+22) (if cc (stage f.r (j+21)) 2 then 0x206198 else 0x20600c) :=
      (h.step o op206006 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    exact go20600c h
  have go205f4d : From f 0x205f4d z := by
    intro j h
    have h : Point f (j+1) 0x205f50 :=
      (h.step o op205f4d rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+2) 0x205f54 :=
      (h.step o op205f50 rfl (g.at205f50 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+3) 0x205f57 :=
      (h.step o op205f54 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+4) 0x205f5b :=
      (h.step o op205f57 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+5) 0x205f65 :=
      (h.step o op205f5b rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+6) 0x205f68 :=
      (h.step o op205f65 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+7) 0x205f6b :=
      (h.step o op205f68 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+8) 0x205f6f :=
      (h.step o op205f6b rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+9) 0x205f74 :=
      (h.step o op205f6f rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+10) 0x205f79 :=
      (h.step o op205f74 rfl trivial (by decide) (fun _ => by decide)).1
    have e : Pushed f.r (j+10) f.root 0x206e60 (R f.r (j+10) 4-8) 0x205f7e :=
      call o h.dest rfl (g.at205f79 h).1 0xee2 b205f79 (by decide)
    obtain ⟨j205f79,h,_⟩ := h.invoke e (g.at205f79 h).2 (by decide)
      fun a => memRun o a (g.args205f79 a)
    exact go205f7e h
  have go205f18 : From f 0x205f18 z := by
    intro j h
    have h : Point f (j+1) 0x205f1d :=
      (h.step o op205f18 rfl (g.at205f18 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+2) (if cc (stage f.r (j+1)) 2 then 0x206198 else 0x205f23) :=
      (h.step o op205f1d rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go206198 hit
    have h : Point f (j+3) 0x205f26 :=
      (h.step o op205f23 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+4) 0x205f29 :=
      (h.step o op205f26 rfl (g.at205f26 h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+5) (if cc (stage f.r (j+4)) 4 then 0x205f4d else 0x205f2b) :=
      (h.step o op205f29 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go205f4d hit
    have h : Point f (j+6) 0x205f2e :=
      (h.step o op205f2b rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+7) 0x205f31 :=
      (h.step o op205f2e rfl (g.at205f2e h) (by decide) (fun _ => by decide)).1
    have h : Point f (j+8) 0x205f36 :=
      (h.step o op205f31 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+9) 0x205f3b :=
      (h.step o op205f36 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j+10) 0x205f3d :=
      (h.step o op205f3b rfl trivial (by decide) (fun _ => by decide)).1
    have e : Pushed f.r (j+10) f.root 0x203380 (R f.r (j+10) 4-8) 0x205f42 :=
      call o h.dest rfl (g.at205f3d h).1 0xffffd43e b205f3d (by decide)
    obtain ⟨j205f3d,h,_⟩ := h.invoke e (g.at205f3d h).2 (by decide)
      fun a => fileRun cb a (g.args205f3d a)
    have h : Point f (j205f3d+1) 0x205f46 :=
      (h.step o op205f42 rfl trivial (by decide) (fun _ => by decide)).1
    have h : Point f (j205f3d+2) (if cc (stage f.r (j205f3d+1)) 4 then 0x205f7e else 0x205f48) :=
      (h.step o op205f46 rfl trivial (by decide) (fun _ => by decide)).1
    rcases pointCases h with hit | h
    · exact go205f7e hit
    have h : Point f (j205f3d+3) 0x206198 :=
      (h.step o op205f48 rfl trivial (by decide) (fun _ => by decide)).1
    exact go206198 h
  exact @go205f18

theorem validateExit (o : Ordinary f.r) (a : Point f k 0x205f18)
    (cb : RamfsReadCb f.r f.root depth file) (g : ValidateAccess f depth file) :
    ∃ l, Reached f.r l f.root 0x20619b ∧ Trail f.r f.first l (Phase.validate.mask f.c) ∧
      R f.r l 4 = R f.r f.first 4 ∧ (R f.r l 0 = noexec ∨ R f.r l 0 = 0) := by
  refine validateBody (z := ∃ l, Reached f.r l f.root 0x20619b ∧
    Trail f.r f.first l (Phase.validate.mask f.c) ∧ R f.r l 4 = R f.r f.first 4 ∧
    (R f.r l 0 = noexec ∨ R f.r l 0 = 0)) o cb g ?_ ?_ a
  · intro j h
    have e : Changed f.r j f.root 0x20619b 0 (R f.r j 3) :=
      mov64RRStep o h.dest 0x48 0xd8 (by decide) rfl b206198
    exact ⟨_,e.dest,h.trail.trans (trailStill e.still),(e.other 4 (by decide)).trans h.ptr,
      .inl (e.val.trans (h.err rfl))⟩
  · intro j h
    have clear : Changed f.r j f.root 0x206198 3 0 :=
      xor32SelfStep o h.dest 0xdb rfl rfl b206196
    have e : Changed f.r (j+1) f.root 0x20619b 0 (R f.r (j+1) 3) :=
      mov64RRStep o clear.dest 0x48 0xd8 (by decide) rfl b206198
    exact ⟨_,e.dest,h.trail.trans (trailStill (clear.still.trans e.still)),
      (e.other 4 (by decide)).trans ((clear.other 4 (by decide)).trans h.ptr),
      .inr (e.val.trans clear.val)⟩

def validateFrame (r : KernelRun) (k : Nat) (root : Word) : Body .validate :=
  ⟨r,root,k+9,bodyScope (R r k 4) (R r k 6) 0⟩

def Stable (r : KernelRun) (k l : Nat) (A : Nat → Prop) :=
  ∀ x : Word, A x.toNat → (M r l)[x]? = (M r k)[x]?

structure SharedTables (r : KernelRun) (k l : Nat) : Prop where
  ofiles : ∀ x : Word, AllOfileBytes x → (M r l)[x]? = (M r k)[x]?
  pipes : ∀ x : Word, AllPipeBytes x → (M r l)[x]? = (M r k)[x]?
  inodes : Stable r k l (fun y => 0x222ae0 ≤ y ∧ y < 0x4292e0)
  blk_bitmap : Stable r k l (fun y => 0x429300 ≤ y ∧ y < 0x629300)
  pipeSteps : ∀ j, k ≤ j → j < l → ∀ x : Word, AllPipeBytes x → (M r (j+1))[x]? = (M r j)[x]?
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j

theorem tablesOfTrail (tr : Trail r k l A)
    (off : ∀ y, 0x211d60 ≤ y → y < 0x629300 → ¬ A y) :
    SharedTables r k l := by
  have keep (x : Word) (lo : 0x211d60 ≤ x.toNat) (hi : x.toNat < 0x629300) :=
    tr.frame x (.inl (by omega)) (off _ lo hi)
  exact ⟨fun x h => keep x h.1 (Nat.lt_trans h.2 (by decide)),
    fun x h => keep x (Nat.le_trans (by decide) h.1) (Nat.lt_trans h.2 (by decide)),
    fun x h => keep x (Nat.le_trans (by decide) h.1) (Nat.lt_trans h.2 (by decide)),
    fun x h => keep x (Nat.le_trans (by decide) h.1) h.2,
    fun j lo hi x h => tr.tick j lo hi x (Nat.lt_trans h.2 (by decide))
      (off _ (Nat.le_trans (by decide) h.1) (Nat.lt_trans h.2 (by decide))),tr.quiet⟩

structure Validated (r : KernelRun) (k l : Nat) (root ret : Word) : Prop where
  returned : AbiReturn r k l root ret (R r k 4) (validateChanges (R r k 4) (R r k 6))
  result : R r l 0 = noexec ∨ R r l 0 = 0
  procs : ∀ s, Stable r k l (procBytes s 0 912)
  tables : SharedTables r k l

theorem elf_validate (o : Ordinary r) (cb : RamfsReadCb r root depth file)
    (a : Entering r k root 0x205f00 ret 6)
    (free : InfoFree (R r k 4) (R r k 6))
    (g : ValidateAccess (validateFrame r k root) depth file) :
    ∃ l, Validated r k l root ret := by
  have pro : Prologue r k root ret 0x205f11 72 :=
    enterSix o a 0x48 b205f00 b205f01 b205f04 b205f06 b205f08 b205f0a b205f0c b205f0d
  have e : Changed r (k+8) root 0x205f18 3 noexec :=
    Trap.mov64Imm32Step o pro.dest 0x48 0xc3 (by decide) rfl rfl 0xfffffff8 b205f11
  have start : Point (validateFrame r k root) (k+9) 0x205f18 :=
    ⟨e.dest,.refl,rfl,fun _ => e.val,by intro eq; cases eq⟩
  obtain ⟨j,d,tr,ptr,ans⟩ := validateExit o start cb g
  have body : Trail r (k+8) j (Phase.validate.mask (bodyScope (R r k 4) (R r k 6) 0)) :=
    (trailStill e.still).trans tr
  have out : Unwound r k j (j+8) root ret (R r j 0) :=
    leaveSix o d 0x48 (ptr.trans ((e.other 4 (by decide)).trans pro.ptr))
      (savedFrame body (fun _ => free) pro.words) a.low
      b20619b b20619f b2061a0 b2061a2 b2061a4 b2061a6 b2061a8 b2061a9
  have all : Trail r k (j+8) (validateChanges (R r k 4) (R r k 6)) :=
    ((trailOfFlow pro.flow (A := validateChanges (R r k 4) (R r k 6)) fun _ => Or.inl).trans
      (body.widen (widenStack .validate 0 (R r k 6) pro.le))).trans (trailStill out.steps)
  have off (y : Nat) (lo : 0x20d210 ≤ y) (hi : y < 0x629300) :
      ¬ validateChanges (R r k 4) (R r k 6) y := by
    have base : 0x1200000 ≤ (R r k 4).toNat := a.stack.words.first.lo
    unfold InfoFree at free
    unfold validateChanges Sched.localStack area
    omega
  refine ⟨j+8,⟨out.dest,out.ptr,out.saved,all⟩,?_,?_,
    tablesOfTrail all (fun y h => off y (Nat.le_trans (by decide) h))⟩
  · change R r j 0 = noexec ∨ R r j 0 = 0 at ans
    change reg (stage r (j+8)) 0 = _ ∨ reg (stage r (j+8)) 0 = _
    rw [out.answer]
    exact ans
  · intro s x hit
    have := s.isLt
    unfold procBytes at hit
    exact all.frame x (.inl (by omega)) (off _ (by omega) (by omega))

end JobChannel.HTTPS.Agent.Low.ElfExec
