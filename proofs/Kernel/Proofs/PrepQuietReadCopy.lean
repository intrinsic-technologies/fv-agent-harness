import Kernel.Proofs.PrepQuietReadCopyGuard

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
open Kernel.Spec.Layout

def Copied (file : Bool) (i : Fin 16) (s va len : Addr) (x y : View) :=
  ∃ u v, Sent file s x u ∧
    Direct.UserCopy.Bulk.Result true i va buf len (s-80) (copyRet file) u v ∧ Tested file v y

variable {m : Ram} {i : Fin 16} {s va len : Addr} {x y : View} {file : Bool}

theorem copy (file : Bool) (st : Stack s) (ctx : Resident m i)
    (va len : Addr) (size : len.toNat ≤ 4096) :
    ∃ n, ∀ {x : View}, x.pc = copyPC file → Source m i s va len x →
      HighCert.Cert n x (Copied file i s va len x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.low m true i va len
  refine ⟨1+(n+tests file),?_⟩
  intro x pc src
  refine HighCert.Track.bind (HighCert.Cert.ofDirect (send st pc src.sp)) ?_
  intro u c
  have arg : Direct.UserCopy.Bulk.user (!true) u = buf :=
    (c.regs 2 (by decide) (by decide)).trans src.src
  refine HighCert.Track.bind (run (src.request st ctx c) arg
    (fun _ _ => src.low st ctx c size) (fun _ _ _ _ => trivial)) ?_
  intro v r
  refine HighCert.Cert.ofDirect ((test_copy (file := file) r.pc).weaken ?_)
  intro y t
  exact ⟨u,v,c,r,t⟩

noncomputable def copyValue (m : Ram) (i : Fin 16) (va len : Addr) :=
  Direct.UserCopy.Access.result m true i va len

structure CopyPost (file : Bool) (m : Ram) (i : Fin 16) (s va len : Addr) (x y : View) : Prop where
  pc : y.pc = if copyValue m i va len = 0 then commitPC file else 0x202686
  sp : y.regs[4] = s
  ax : y.regs[0] = Direct.UserCopy.Leaf.fault
  bx : y.regs[3] = x.regs[3]
  r12 : y.regs[12] = x.regs[12]
  frame : Frame (fun a => ¬ Window (s.toNat-96) 96 a ∧
    ¬ (c6iMetalLayout.slotRange i).contains a) x.ram y.ram
  failed : copyValue m i va len ≠ 0 →
    Frame (fun a => ¬ Window (s.toNat-96) 96 a) x.ram y.ram

theorem Copied.post (c : Copied file i s va len x y) (st : Stack s) (src : Source m i s va len x) :
    CopyPost file m i s va len x y := by
  obtain ⟨u,v,call,r,t⟩ := c
  have pages : Frame (SlotInit.pages i) m u.ram := (src.stored st call).mono (fun _ => st.tables)
  have eq : v.regs[0] = copyValue m i va len :=
    r.result.trans (Direct.UserCopy.Access.result_frame pages _ _ _)
  have lo := st.lo
  have base := st.bottom
  have fr : Frame (fun a => ¬ Window (s.toNat-96) 96 a) x.ram u.ram := by
    rw [call.mem]
    refine (st.push_frame _ _).mono ?_
    intro a ha
    unfold Window at ha ⊢
    omega
  have scratch (a : Addr) (ha : ¬ Window (s.toNat-96) 96 a) :
      ¬ Direct.UserCopy.Bulk.scratch (s-80) a := by
    unfold Direct.UserCopy.Bulk.scratch Window
    unfold Window at ha
    omega
  refine ⟨by rw [t.pc,eq],by rw [t.sp,r.sp,BitVec.sub_add_cancel],t.ax,
    t.bx.trans (r.bx.trans (call.regs 3 (by decide) (by decide))),
    t.r12.trans (r.r12.trans (call.regs 12 (by decide) (by decide))),?_,?_⟩
  · rw [t.mem]
    exact (fr.mono fun _ ha => ha.1).trans (r.frame.mono fun a ha => ⟨scratch a ha.1,ha.2⟩)
  · intro fail
    rw [t.mem]
    exact fr.trans ((r.unchanged (.inr (by rw [eq]; exact fail))).mono scratch)

end Kernel.Proofs.Direct.SlotModel.SysRead
