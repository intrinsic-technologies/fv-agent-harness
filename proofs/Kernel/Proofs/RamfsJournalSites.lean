import Kernel.Proofs.RamfsSites
import Kernel.Proofs.JournalBlocks

namespace Kernel.Proofs.Direct.Ramfs
open NicExec

macro "journal_rf_enter " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip208025 with [$args,*]
   journal_direct_call ip208028 to 0x2037f0 return 0x20802d with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip2037f0 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip2037f1 with [$args,*]
   journal_reg_step ip2037f4 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip2037f6 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip2037f8 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip2037fa with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip2037fc with [$args,*]
   · direct_guard [$args,*]
   journal_extra_step ip2037fd with [$args,*]))

macro "journal_rf_root_call " "[" args:term,* "]" : tactic => `(tactic|
  (journal_wide_step ip203801 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip203805 with [$args,*]
   journal_direct_step ip20380a with [$args,*]
   journal_direct_step ip20380f with [$args,*]
   journal_direct_call ip203811 to 0x206ef0 return 0x203816 with [$args,*]
   · direct_guard [$args,*]))

macro "journal_rf_root_fields " "[" args:term,* "]" : tactic => `(tactic|
  (refine GuardCert.storeRip ip203816 0x222ae0 0x203821 1 (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ (by direct_off_mac) ?_
   · direct_guard [$args,*]
   refine GuardCert.storeRip ip203821 0x222af0 0x20382c 0x41ed (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ (by direct_off_mac) ?_
   · direct_guard [$args,*]
   journal_reg_step ip20382c with [$args,*]
   refine GuardCert.store64Rip ip203836 0x222af8 0x20383d (by decide +kernel) (by decide) rfl ?_ (by direct_off_mac) ?_
   all_goals try direct_wide
   · direct_guard [$args,*]))

macro "journal_rf_root_next " "[" args:term,* "]" : tactic => `(tactic|
  (refine GuardCert.storeRip ip20383d 0x4292e0 0x203848 2 (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ (by direct_off_mac) ?_
   · direct_guard [$args,*]
   refine GuardCert.storeRip ip203848 0x4292e8 0x203853 0 (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ (by direct_off_mac) ?_
   · direct_guard [$args,*]
   journal_direct_step ip203853 with [$args,*]
   journal_extra_step ip203858 with [$args,*]
   journal_byte_step ip20385e with [$args,*]))

macro "journal_rf_secret_test " "[" args:term,* "]" : tactic => `(tactic|
  (journal_extra_step ip203860 with [$args,*]
   journal_read_step ip203867 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip20386e with [$args,*]
   journal_direct_jcc ip203871 to 0x2038df else 0x203873))

macro "journal_rf_secret_call " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203873 with [$args,*]
   journal_direct_step ip20387a with [$args,*]
   journal_direct_step ip20387f with [$args,*]
   journal_direct_step ip203882 with [$args,*]
   journal_direct_call ip203884 to 0x206ef0 return 0x203889 with [$args,*]
   · direct_guard [$args,*]))

macro "journal_rf_secret_number " "[" args:term,* "]" : tactic => `(tactic|
  (refine GuardCert.load64Rip ip203889 0x4292e0 0x203890 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   journal_wide_step ip203890 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203893 with [$args,*]
   refine GuardCert.store64Rip ip203896 0x4292e0 0x20389d (by decide +kernel) (by decide) rfl ?_ (by direct_off_mac) ?_
   all_goals try direct_wide
   · direct_guard [$args,*]))

macro "journal_rf_secret_fields " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip20389d with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip2038a8 with [$args,*]
   journal_wide_step ip2038b2 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip2038b9 with [$args,*]
   journal_direct_step ip2038bb with [$args,*]))

macro "journal_rf_secret_name " "[" args:term,* "]" : tactic => `(tactic|
  (journal_byte_step ip2038c0 with [$args,*]
   · direct_guard [$args,*]
   journal_byte_step ip2038c7 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip2038cb with [$args,*]
   journal_direct_step ip2038ce with [$args,*]
   journal_direct_jcc ip2038d2 to 0x2038c0 else 0x2038d4))

macro "journal_rf_secret_done " "[" args:term,* "]" : tactic => `(tactic|
  (journal_extra_step ip2038d4 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip2038dc with [$args,*]
   journal_reg_step ip2038df with [$args,*]
   journal_direct_jcc ip2038e2 to 0x203902 else 0x2038e4))

macro "journal_rf_key_entry " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip203920 with [$args,*]
   journal_extra_step ip203925 with [$args,*]
   journal_wide_step ip20392b with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip20392f with [$args,*]))

macro "journal_rf_key_test " "[" args:term,* "]" : tactic => `(tactic|
  (journal_extra_step ip203930 with [$args,*]
   journal_read_step ip203937 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip20393e with [$args,*]
   journal_direct_jcc ip203941 to 0x2039af else 0x203943))

macro "journal_rf_key_call " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203943 with [$args,*]
   journal_direct_step ip20394a with [$args,*]
   journal_direct_step ip20394f with [$args,*]
   journal_direct_step ip203952 with [$args,*]
   journal_direct_call ip203954 to 0x206ef0 return 0x203959 with [$args,*]
   · direct_guard [$args,*]))

macro "journal_rf_key_number " "[" args:term,* "]" : tactic => `(tactic|
  (journal_read_step ip203959 with [$args,*]
   · direct_guard [$args,*]
   refine GuardCert.load64Rip ip20395d 0x4292e0 0x203964 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   journal_wide_step ip203964 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203967 with [$args,*]
   refine GuardCert.store64Rip ip20396a 0x4292e0 0x203971 (by decide +kernel) (by decide) rfl ?_ (by direct_off_mac) ?_
   all_goals try direct_wide
   · direct_guard [$args,*]))

macro "journal_rf_key_fields " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip203971 with [$args,*]
   · direct_guard [$args,*]
   journal_extra_step ip20397c with [$args,*]
   · direct_guard [$args,*]
   journal_extra_step ip203983 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip20398e with [$args,*]))

macro "journal_rf_key_name " "[" args:term,* "]" : tactic => `(tactic|
  (journal_byte_step ip203990 with [$args,*]
   · direct_guard [$args,*]
   journal_byte_step ip203997 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip20399b with [$args,*]
   journal_direct_step ip20399e with [$args,*]
   journal_direct_jcc ip2039a2 to 0x203990 else 0x2039a4))

macro "journal_rf_key_finish " "[" args:term,* "]" : tactic => `(tactic|
  (journal_extra_step ip2039a4 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip2039ac with [$args,*]))

macro "journal_rf_key_found " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip2039af with [$args,*]
   journal_direct_jcc ip2039b2 to 0x2039d4 else 0x2039b4))

macro "journal_rf_key_skip " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip2039b4 with [$args,*]
   journal_reg_step ip2039b7 with [$args,*]
   journal_reg_step ip2039be with [$args,*]
   journal_direct_jcc32 ip2039c5 to 0x203930 else 0x2039cb))

macro "journal_rf_work_entry " "[" args:term,* "]" : tactic => `(tactic|
  (journal_wide_step ip2039f5 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip2039f9 with [$args,*]
   journal_extra_step ip2039fe with [$args,*]
   journal_direct_step ip203a04 with [$args,*]))

macro "journal_rf_work_test " "[" args:term,* "]" : tactic => `(tactic|
  (journal_extra_step ip203a10 with [$args,*]
   journal_read_step ip203a17 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203a1e with [$args,*]
   journal_direct_jcc ip203a21 to 0x203a9f else 0x203a23))

macro "journal_rf_work_call " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203a23 with [$args,*]
   journal_direct_step ip203a2a with [$args,*]
   journal_direct_step ip203a2f with [$args,*]
   journal_direct_step ip203a32 with [$args,*]
   journal_direct_call ip203a34 to 0x206ef0 return 0x203a39 with [$args,*]
   · direct_guard [$args,*]))

macro "journal_rf_work_number " "[" args:term,* "]" : tactic => `(tactic|
  (refine GuardCert.load64Rip ip203a39 0x4292e0 0x203a40 (by decide +kernel) (by decide) rfl ?_ ?_
   all_goals try direct_wide
   · direct_guard [$args,*]
   journal_wide_step ip203a40 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203a43 with [$args,*]
   refine GuardCert.store64Rip ip203a46 0x4292e0 0x203a4d (by decide +kernel) (by decide) rfl ?_ (by direct_off_mac) ?_
   all_goals try direct_wide
   · direct_guard [$args,*]))

macro "journal_rf_work_fields " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203a4d with [$args,*]
   journal_wide_step ip203a57 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203a5e with [$args,*]
   journal_wide_step ip203a68 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip203a6f with [$args,*]
   journal_direct_step ip203a71 with [$args,*]))

macro "journal_rf_work_name " "[" args:term,* "]" : tactic => `(tactic|
  (journal_byte_step ip203a80 with [$args,*]
   · direct_guard [$args,*]
   journal_byte_step ip203a87 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203a8b with [$args,*]
   journal_direct_step ip203a8e with [$args,*]
   journal_direct_jcc ip203a92 to 0x203a80 else 0x203a94))

macro "journal_rf_work_finish " "[" args:term,* "]" : tactic => `(tactic|
  (journal_extra_step ip203a94 with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip203a9c with [$args,*]))

macro "journal_rf_work_found " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203a9f with [$args,*]
   journal_direct_jcc ip203aa2 to 0x203ac8 else 0x203aa4))

macro "journal_rf_work_skip " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203aa4 with [$args,*]
   journal_reg_step ip203aa7 with [$args,*]
   journal_reg_step ip203aae with [$args,*]
   journal_direct_jcc32 ip203ab5 to 0x203a10 else 0x203abb))

macro "journal_rf_work_next " "[" args:term,* "]" : tactic => `(tactic|
  (journal_read_step ip203ac8 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203acc with [$args,*]
   journal_direct_jcc ip203acf to 0x203b50 else 0x203ad1
   journal_direct_step ip203ad1 with [$args,*]
   · direct_guard [$args,*]))

macro "journal_rf_limit " "[" args:term,* "]" : tactic => `(tactic|
  (journal_read_step ip203ad7 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203adb with [$args,*]
   journal_direct_step ip203ae2 with [$args,*]
   journal_reg_step ip203ae7 with [$args,*]
   journal_reg_step ip203aeb with [$args,*]
   journal_direct_jcc ip203aee to 0x203b41 else 0x203af0))

macro "journal_rf_blocks_start " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203af0 with [$args,*]
   journal_reg_step ip203af7 with [$args,*]
   journal_extra_step ip203afb with [$args,*]
   journal_direct_step ip203b02 with [$args,*]
   journal_direct_step ip203b04 with [$args,*]))

macro "journal_rf_bit " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip203b10 with [$args,*]
   journal_extra_step ip203b15 with [$args,*]
   journal_direct_step ip203b18 with [$args,*]
   journal_reg_step ip203b1b with [$args,*]
   journal_extra_step ip203b1f with [$args,*]
   · direct_guard [$args,*]))

macro "journal_rf_ptr " "[" args:term,* "]" : tactic => `(tactic|
  (journal_reg_step ip203b27 with [$args,*]
   journal_direct_step ip203b2b with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip203b32 with [$args,*]
   journal_byte_step ip203b35 with [$args,*]
   journal_direct_jcc ip203b38 to 0x203b10 else 0x203b3a))

macro "journal_rf_length " "[" args:term,* "]" : tactic => `(tactic|
  (journal_wide_step ip203b3a with [$args,*]
   · direct_guard [$args,*]))

macro "journal_rf_exit " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip203b41 with [$args,*]
   journal_direct_step ip203b45 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203b46 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203b48 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203b4a with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip203b4c with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip203b4e with [$args,*]
   · direct_guard [$args,*]
   journal_direct_return ip203b4f to 0x20802d with [$args,*]))

end Kernel.Proofs.Direct.Ramfs
