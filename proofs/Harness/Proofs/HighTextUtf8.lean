import Harness.Proofs.HighTextLoop
import Harness.Proofs.HighAdmitProtectedLib

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)
open History.Machine (PrivateCursor PrivatePC Space CertPush privateStill)
open ServiceElf.Transport (CertWalk ProtectedWalk CertLibAt SafeReturn certRecord certLibLeave
  ProtectedLibAt protectedLibLeave)
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

open Ulib
open ToolsArgs (LibLayout libSpill)
variable [DataModel σ] [StackModel σ]

private theorem empty_ret (safe : SafeReturn (stackTop s)) (h : PrivateCursor code s t 0x2a14) (g : gpr t = gpr s)
    (read : DataReadable s (stackPtr s) 8) (target : (stackTop s).toNat < memoryLimit σ) :
    ∃ u, ToolsArgs.Returned code s u s.external 1 ∧ CertWalk s u ∧
      (Space s 8 → PrivatePC (stackTop s) → ProtectedWalk s u) := by
  obtain ⟨a,pa,ga⟩ := step2a14 h
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga,g]; rfl
  have top : stackTop a = stackTop s := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [sp,pa.mem]; rfl
  obtain ⟨u,ret⟩ := Binary.ret pa.toSite (by rw [sp]; exact read.of_external_eq pa.mem)
    (by rw [top]; exact target) rfl rfl
  have path := pa.route.join (u := u)
    (.cons (by rw [Member,pa.rip]; decide) ret.step (.nil _))
  have cert := certRecord pa.toSite
    (ret_effect_step_data (pcAt 0x2a19)) (ret_effect_exact_data (pcAt 0x2a19))
    ⟨⟨pa.rip,by rw [sp]; exact read.of_external_eq pa.mem⟩,by rw [top]; exact target⟩
    rfl rfl ret.step (by rw [ret.rip,top]; exact safe.edge _)
  refine ⟨u,⟨.start path,ret.rip.trans top,ret.ready,by rw [ret.rsp,sp],
    ret.mem.trans pa.mem,?_,by rw [ret.keep 0 (by decide),ga]; rfl⟩,pa.cert.join (.one cert),
    fun _ away => pa.secure.join (.one cert (privateStill ret.mem) (away.target (ret.rip.trans top)))⟩
  intro j hj
  obtain ⟨nz,ns⟩ := (show ∀ r ∈ preserved, r ≠ 0 ∧ r ≠ 4 by decide) j hj
  rw [ret.keep j (by simpa using ns),ga,g,setReg,ite_eq_right nz]

private theorem enter [Separate σ] (h : PrivateCursor code s t 0x2968) (g : gpr t = gpr s)
    (l : LibLayout code s) :
    ∃ u, CertLibAt code s u 0x2973 (libSpill s) ∧ gpr u 0 = 0 ∧ gpr u 1 = 1 ∧
      dword u 6 = dword s 6 ∧ gpr u 7 = gpr s 7 ∧ (Space s 8 → ProtectedWalk s u) := by
  have sp : pushAddr t = pushAddr s := by
    change gpr t 4 - 8 = _
    rw [g]; rfl
  have room : DataWritable t (pushAddr t) 8 := by rw [sp]; exact l.room.of_external_eq h.mem
  obtain ⟨a,w⟩ := h.toSite.pushReg room 0x2969 5 1
    (push_r64_effect_step_data (pcAt 0x2968) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt 0x2968) 0x55 (by decide)) rfl rfl rfl
  have cert := certRecord h.toSite
    (push_r64_effect_step_data (pcAt 0x2968) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt 0x2968) 0x55 (by decide))
    ⟨h.rip,room⟩ rfl rfl w.step (by rw [w.rip]; decide)
  have push : CertPush t a 0x2969 (gpr t 5) := ⟨w,cert⟩
  have mem : a.external = libSpill s := by rw [w.mem,h.mem,sp,g]; rfl
  have site : Binary.Site code a 0x2969 := ⟨w.ready,w.rip,h.wide,l.code a mem⟩
  obtain ⟨b,pb,gb⟩ := step2969 (PrivateCursor.start site)
  obtain ⟨c,pc,gc⟩ := step296c pb
  obtain ⟨u,pu,gu⟩ := step2971 pc
  rw [BitVec.xor_self] at gu
  have path := h.route.join (.cons (by rw [Member,h.rip]; decide) w.step pu.route)
  have keep : ∀ r ∈ ([3,6,7,12,13,14,15] : List Reg), gpr u r = gpr s r := by
    intro r hr
    obtain ⟨nz,ne,ns,nb⟩ := (show ∀ r ∈ ([3,6,7,12,13,14,15] : List Reg),
      r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 4 ∧ r ≠ 5 by decide) r hr
    rw [gu,gc,gb]
    simp only [setReg,ite_eq_right nz,ite_eq_right ne,ite_eq_right nb]
    rw [w.keep r (by simpa using ns),g]
  refine ⟨u,⟨pu.toSite,path,h.cert.join (.cons cert pu.cert),pu.mem.trans mem,?_,?_⟩,
    by rw [gu]; rfl,by rw [gu,gc]; rfl,by rw [dword,keep 6 (by decide)]; rfl,keep 7 (by decide),?_⟩
  · change gpr u 4 = _; rw [gu,gc,gb]; exact w.sp.trans sp
  · intro r hr
    exact keep r ((show ∀ j ∈ ([3,12,13,14,15] : List Reg),
      j ∈ ([3,6,7,12,13,14,15] : List Reg) by decide) r hr)
  · intro space
    have rt : Space t 8 := by
      unfold Space
      rw [show stackPtr t = stackPtr s by change gpr t 4 = _; rw [g]; rfl]
      exact space
    exact h.secure.join ((push.secure rt).join pu.secure)

private theorem leave (safe : SafeReturn (stackTop s))
    (h : CertLibAt code s t 0x2a12 (libSpill s)) (l : LibLayout code s)
    (guarded : Space s 8 → ProtectedWalk s t) :
    ∃ u, ToolsArgs.Returned code s u (libSpill s) (gpr t 0) ∧ CertWalk s u ∧
      (Space s 8 → PrivatePC (stackTop s) → ProtectedWalk s u) := by
  by_cases ok : Space s 8 ∧ PrivatePC (stackTop s)
  · have p : ProtectedLibAt code s t 0x2a12 (libSpill s) :=
      ⟨h.toSite,h.path,guarded ok.1,h.mem,h.sp,h.saved⟩
    obtain ⟨u,ret,walk⟩ := protectedLibLeave ok.2 safe p l.toLibMemory 0x2a13 rfl rfl rfl rfl rfl
    exact ⟨u,ret,walk.walk,fun _ _ => walk⟩
  obtain ⟨u,ret,walk⟩ := certLibLeave safe h l.toLibMemory 0x2a13 rfl rfl rfl rfl rfl
  exact ⟨u,ret,walk,fun room away => (ok ⟨room,away⟩).elim⟩

variable [Separate σ]

theorem text_ret (h : Binary.Site code s 0x2960)
    (l : LibLayout code s) (ra : DataReadable s (stackPtr s) 8)
    (r : Scan s bs) (under : (gpr s 7).toNat + bs.length ≤ (pushAddr s).toNat)
    (safe : SafeReturn (stackTop s)) :
    ∃ t, ToolsArgs.Returned code s t (after s bs) (if text bs then 1 else 0) ∧ CertWalk s t ∧
      (Space s 8 → PrivatePC (stackTop s) → ProtectedWalk s t) := by
  obtain ⟨a,pa,ga,fa⟩ := step2960 (PrivateCursor.start h)
  obtain ⟨b,pb,gb⟩ := step2962 pa
  rw [fa,r.len] at pb
  unfold after
  by_cases nil : bs = []
  · subst bs
    rw [ite_eq_left rfl,Units.nil.text]
    exact empty_ret safe pb (gb.trans ga) ra l.target
  rw [ite_eq_right nil]
  rw [nonzero (List.length_pos_iff.mpr nil) r.size] at pb
  obtain ⟨c,hc,zero,one,len,ptr,guarded⟩ := enter pb (gb.trans ga) l
  have ch := Binary.store (s := s) (t := c) (x := pushAddr s) (v := gpr s 5)
    hc.mem (Nat.le_trans l.room.low MemoryLayout.limit_le)
  have scan : Scan c bs :=
    ⟨len.trans r.len,r.size,by rw [ptr]; exact r.src.move ch under (Nat.le_of_lt (pushAddr s).isLt)⟩
  obtain ⟨d,pd,st⟩ := loop hc.toSite scan nil one
  cases ok : text bs <;> rw [ok] at pd
  · obtain ⟨t,ret,walk,held⟩ := leave safe (hc.move pd.toCertCursor st.keep) l
      (fun room => (guarded room).join pd.secure)
    rw [st 0 (by decide),zero] at ret
    exact ⟨t,ret,walk,held⟩
  · obtain ⟨e,pe,ge⟩ := step2a0d pd
    have keep : ∀ r ∈ libFixed, gpr e r = gpr c r := by
      intro i hi
      have ne := (show ∀ j ∈ libFixed, j ≠ 0 by decide) i hi
      rw [ge,setReg,ite_eq_right ne]; exact st.keep i hi
    obtain ⟨t,ret,walk,held⟩ := leave safe (hc.move pe.toCertCursor keep) l
      (fun room => (guarded room).join pe.secure)
    have v : gpr e 0 = 1 := by rw [ge]; rfl
    rw [v] at ret
    exact ⟨t,ret,walk,held⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked
